//
// Created by Troy Frever on 6/30/25.
//

#include <catch2/catch_test_macros.hpp>
#include <array>
#include <cerrno>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <memory>
#include <signal.h>
#include <spawn.h>
#include <sstream>
#include <stdexcept>
#include <system_error>
#include <sys/types.h>
#include <sys/wait.h>
#include <thread>
#include <unistd.h>
#include <vector>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif
#include <netcdf>
#include "load.h"
#include "map.h"
#include "hydro.h"
#include "initial_population.h"
#include "model_config_map.h"
#include "custom_exceptions.h"
#include "catch2/catch_approx.hpp"

void removeSkippedHydroNodes(std::vector<DistribHydroNode> &nodes, const std::vector<bool> &skipNode);
void assignHydroNodesToMapNodes(std::vector<MapNode *> &map, std::vector<DistribHydroNode> &hydroNodes);

extern char **environ;

class TemporaryHydroFile {
public:
    TemporaryHydroFile() {
        const auto timestamp = std::chrono::steady_clock::now().time_since_epoch().count();
        path_ = std::filesystem::temp_directory_path() / ("hydro_loader_test_" + std::to_string(timestamp) + ".nc");
    }

    ~TemporaryHydroFile() {
        std::error_code error;
        std::filesystem::remove(path_, error);
    }

    const std::filesystem::path &path() const { return path_; }

private:
    std::filesystem::path path_;
};

class TemporaryMapFiles {
public:
    explicit TemporaryMapFiles(bool disconnected) {
        const auto timestamp = std::chrono::steady_clock::now().time_since_epoch().count();
        directory_ = std::filesystem::temp_directory_path() / ("map_loader_test_" + std::to_string(timestamp));
        std::filesystem::create_directories(directory_);

        locationFilePath_ = directory_ / "locations.csv";
        geometryFilePath_ = directory_ / "geometry.csv";
        edgeFilePath_ = directory_ / "edges.csv";
        habitatFilePath_ = directory_ / "habitats.csv";

        const int nodeCount = disconnected ? 4 : 2;
        std::ofstream locations(locationFilePath_);
        std::ofstream geometry(geometryFilePath_);
        std::ofstream habitats(habitatFilePath_);
        locations << "node,x,y\n";
        geometry << "node,x,y,area\n";
        habitats << "node,habitat\n";
        for (int nodeId = 1; nodeId <= nodeCount; ++nodeId) {
            locations << nodeId << ',' << nodeId << ",0\n";
            geometry << nodeId << ',' << nodeId << ",0,1\n";
            habitats << nodeId << ",open water\n";
        }

        std::ofstream edges(edgeFilePath_);
        edges << "source,target,length\n1,2,1\n";
        if (disconnected) {
            edges << "3,4,1\n";
        }
    }

    ~TemporaryMapFiles() {
        std::error_code error;
        std::filesystem::remove_all(directory_, error);
    }

    std::string locationFilePath() const { return locationFilePath_.string(); }
    std::string edgeFilePath() const { return edgeFilePath_.string(); }
    std::string geometryFilePath() const { return geometryFilePath_.string(); }
    std::string habitatFilePath() const { return habitatFilePath_.string(); }

private:
    std::filesystem::path directory_;
    std::filesystem::path locationFilePath_;
    std::filesystem::path edgeFilePath_;
    std::filesystem::path geometryFilePath_;
    std::filesystem::path habitatFilePath_;
};

void loadMapFromTestFiles(const TemporaryMapFiles &files, std::vector<MapNode *> &nodes,
                          std::vector<DistribHydroNode> &hydroNodes, float hydroX = 1.0f) {
    hydroNodes.emplace_back(101);
    hydroNodes.back().x = hydroX;
    hydroNodes.back().y = 0.0f;
    std::vector<InitialPopulation> initialPopulations(1);
    initialPopulations[0].entryNodeIds = {1};
    std::vector<MapNode *> monitoringPoints;
    std::vector<SamplingSite *> samplingSites;
    ModelConfigMap configMap;
    std::string locationFilePath = files.locationFilePath();
    std::string edgeFilePath = files.edgeFilePath();
    std::string geometryFilePath = files.geometryFilePath();
    std::string habitatFilePath = files.habitatFilePath();
    loadMap(nodes, locationFilePath, edgeFilePath, geometryFilePath, habitatFilePath,
            hydroNodes, initialPopulations, monitoringPoints, samplingSites, 0.0f, configMap);
    for (SamplingSite *samplingSite : samplingSites) {
        delete samplingSite;
    }
}

struct MapNodesOwner {
    std::vector<MapNode *> nodes;

    ~MapNodesOwner() {
        for (MapNode *node : nodes) {
            delete node;
        }
    }
};

struct ChildProcessResult {
    int exitCode;
    std::string output;
    bool timedOut;
};

std::string testExecutablePath() {
#ifdef __APPLE__
    uint32_t size = 0;
    _NSGetExecutablePath(nullptr, &size);
    std::vector<char> path(size);
    REQUIRE(_NSGetExecutablePath(path.data(), &size) == 0);
    return path.data();
#else
    return std::filesystem::read_symlink("/proc/self/exe").string();
#endif
}

ChildProcessResult loadMapInChildProcess(const std::string &testName,
                                        std::chrono::milliseconds timeout = std::chrono::seconds(10)) {
    std::unique_ptr<FILE, decltype(&std::fclose)> outputFile(std::tmpfile(), &std::fclose);
    REQUIRE(outputFile != nullptr);
    const int outputDescriptor = fileno(outputFile.get());

    posix_spawn_file_actions_t actions;
    REQUIRE(posix_spawn_file_actions_init(&actions) == 0);
    const int stdoutResult = posix_spawn_file_actions_adddup2(&actions, outputDescriptor, STDOUT_FILENO);
    const int stderrResult = posix_spawn_file_actions_adddup2(&actions, outputDescriptor, STDERR_FILENO);
    if (stdoutResult != 0 || stderrResult != 0) {
        posix_spawn_file_actions_destroy(&actions);
        FAIL("Could not redirect child process output");
    }

    std::string executable = testExecutablePath();
    std::string testFilter = testName;
    char reporterFlag[] = "--reporter";
    char reporter[] = "console";
    char *arguments[] = {executable.data(), testFilter.data(), reporterFlag, reporter, nullptr};
    pid_t child = 0;
    const int spawnResult = posix_spawn(&child, executable.c_str(), &actions, nullptr, arguments, environ);
    posix_spawn_file_actions_destroy(&actions);
    REQUIRE(spawnResult == 0);

    int status = 0;
    pid_t waitResult = 0;
    const auto deadline = std::chrono::steady_clock::now() + timeout;
    do {
        waitResult = waitpid(child, &status, WNOHANG);
        if (waitResult == child || (waitResult == -1 && errno != EINTR)) {
            break;
        }
        waitResult = 0;
        std::this_thread::sleep_for(std::chrono::milliseconds(10));
    } while (std::chrono::steady_clock::now() < deadline);
    const bool timedOut = waitResult == 0;
    if (timedOut) {
        kill(child, SIGKILL);
        do {
            waitResult = waitpid(child, &status, 0);
        } while (waitResult == -1 && errno == EINTR);
    }
    REQUIRE(waitResult == child);
    REQUIRE((timedOut || WIFEXITED(status)));

    REQUIRE(std::fseek(outputFile.get(), 0, SEEK_SET) == 0);
    std::string output;
    char buffer[256];
    size_t bytesRead;
    while ((bytesRead = std::fread(buffer, 1, sizeof(buffer), outputFile.get())) > 0) {
        output.append(buffer, bytesRead);
    }
    REQUIRE(std::ferror(outputFile.get()) == 0);
    return {timedOut ? -1 : WEXITSTATUS(status), output, timedOut};
}

void writeHydroFixture(const std::filesystem::path &path, const std::vector<int> &ids,
                       const std::vector<float> &x, const std::vector<float> &y,
                       const std::array<std::vector<float>, 6> &series, size_t timeCount) {
    netCDF::NcFile file(path.string(), netCDF::NcFile::FileMode::replace);
    const auto timeDimension = file.addDim("time", timeCount);
    const auto nodeDimension = file.addDim("node", ids.size());
    const auto nodeIndexVar = file.addVar("node_index", netCDF::ncInt, nodeDimension);
    const auto xVar = file.addVar("x", netCDF::ncFloat, nodeDimension);
    const auto yVar = file.addVar("y", netCDF::ncFloat, nodeDimension);
    const std::vector<netCDF::NcDim> dimensions{timeDimension, nodeDimension};
    const std::array<std::string, 5> names{"u", "v", "zeta", "temperature", "salinity"};

    nodeIndexVar.putVar(ids.data());
    xVar.putVar(x.data());
    yVar.putVar(y.data());
    for (size_t variableIndex = 0; variableIndex < names.size(); ++variableIndex) {
        auto variable = file.addVar(names[variableIndex], netCDF::ncFloat, dimensions);
        variable.putVar(series[variableIndex].data());
    }

    auto wetVar = file.addVar("is_wet", netCDF::NcType(netCDF::NcType::nc_BYTE), dimensions);
    wetVar.setFill(true, static_cast<signed char>(-1));
    std::vector<signed char> wetness(series[5].size());
    for (size_t index = 0; index < series[5].size(); ++index) {
        wetness[index] = static_cast<signed char>(series[5][index]);
    }
    wetVar.putVar(wetness.data());
}

class CoutRedirect {
public:
    explicit CoutRedirect(std::ostream &destination) : original_(std::cout.rdbuf(destination.rdbuf())) {}
    ~CoutRedirect() { std::cout.rdbuf(original_); }

private:
    std::streambuf *original_;
};

// Helper function to create a MapNode for testing
auto createTestNode(int id = 0, HabitatType type = HabitatType::Distributary) {
    auto node = std::make_unique<MapNode>(type, 0.0f, 0.0f, 0.0f);
    node->id = id;
    return node;
}

MapNode *addOwnedMapNode(MapNodesOwner &map, int id, float x, float y) {
    auto node = createTestNode(id);
    node->x = x;
    node->y = y;
    MapNode *mapNode = node.release();
    map.nodes.push_back(mapNode);
    return mapNode;
}

void connectMapNodes(MapNode *source, MapNode *target, float length) {
    const Edge edge(source, target, length);
    source->edges.push_back(edge);
    target->edges.push_back(edge);
}

void addHydroNode(std::vector<DistribHydroNode> &hydroNodes, unsigned id, float x, float y = 0.0f) {
    hydroNodes.emplace_back(id);
    hydroNodes.back().x = x;
    hydroNodes.back().y = y;
}

TEST_CASE("checkAndAddEdge functionality (unified edges)", "[edges]") {
    auto source = createTestNode(1);
    auto target = createTestNode(2);

    SECTION("Adding new non-redundant edge") {
        Edge edge(source.get(), target.get(), 1.0f);

        checkAndAddEdge(edge);

        REQUIRE(source->edges.size() == 1);
        REQUIRE(target->edges.size() == 1);

        REQUIRE(source->edges[0].source == source.get());
        REQUIRE(source->edges[0].target == target.get());
        REQUIRE(target->edges[0].source == source.get());
        REQUIRE(target->edges[0].target == target.get());

        REQUIRE(source->edges[0].otherEnd(source.get()) == target.get());
        REQUIRE(target->edges[0].otherEnd(target.get()) == source.get());
    }

    SECTION("Redundant edge (reverse direction exists)") {
        // Add reverse first via the public API so the graph is in a valid state
        Edge reverseEdge(target.get(), source.get(), 1.0f);
        checkAndAddEdge(reverseEdge);

        // Now attempt to add the reverse of that (should be rejected)
        Edge edge(source.get(), target.get(), 1.0f);
        checkAndAddEdge(edge);

        REQUIRE(source->edges.size() == 1);
        REQUIRE(target->edges.size() == 1);

        REQUIRE(source->edges[0].source == target.get());
        REQUIRE(source->edges[0].target == source.get());
        REQUIRE(target->edges[0].source == target.get());
        REQUIRE(target->edges[0].target == source.get());
    }

    SECTION("Duplicate edge (same direction)") {
        Edge edge1(source.get(), target.get(), 1.0f);
        source->edges.push_back(edge1);
        target->edges.push_back(edge1);

        Edge edge2(source.get(), target.get(), 1.0f);
        checkAndAddEdge(edge2);

        REQUIRE(source->edges.size() == 1);
        REQUIRE(target->edges.size() == 1);
    }

    SECTION("Multiple non-redundant edges") {
        auto node1 = createTestNode(1);
        auto node2 = createTestNode(2);
        auto node3 = createTestNode(3);

        Edge edge1(node1.get(), node2.get(), 1.0f);
        Edge edge2(node2.get(), node3.get(), 1.0f);

        checkAndAddEdge(edge1);
        checkAndAddEdge(edge2);

        REQUIRE(node1->edges.size() == 1);
        REQUIRE(node2->edges.size() == 2);
        REQUIRE(node3->edges.size() == 1);

        // Spot-check adjacency via otherEnd
        REQUIRE(node1->edges[0].otherEnd(node1.get()) == node2.get());
        REQUIRE(node3->edges[0].otherEnd(node3.get()) == node2.get());
    }

    SECTION("Edge with same source and target") {
        Edge selfEdge(source.get(), source.get(), 1.0f);

        checkAndAddEdge(selfEdge);

        REQUIRE(source->edges.empty());
    }

    SECTION("Edge exists in source->edges but not target->edges") {
        Edge edge1(source.get(), target.get(), 1.0f);
        source->edges.push_back(edge1);

        CHECK(source->edges.size() == 1);
        CHECK(target->edges.empty());

        Edge edge2(source.get(), target.get(), 1.0f);
        checkAndAddEdge(edge2);

        INFO("Edge should get added to target->edges but not duplicated in source->edges");
        CHECK(source->edges.size() == 1);
        REQUIRE(target->edges.size() == 1);

        REQUIRE(source->edges[0].source == source.get());
        REQUIRE(source->edges[0].target == target.get());
        REQUIRE(target->edges[0].source == source.get());
        REQUIRE(target->edges[0].target == target.get());
    }

    SECTION("Edge exists in target->edges but not source->edges") {
        Edge edge1(source.get(), target.get(), 1.0f);
        target->edges.push_back(edge1);

        CHECK(source->edges.empty());
        CHECK(target->edges.size() == 1);

        Edge edge2(source.get(), target.get(), 1.0f);
        checkAndAddEdge(edge2);

        INFO("Edge should get added to source->edges but not duplicated in target->edges");
        CHECK(target->edges.size() == 1);
        REQUIRE(source->edges.size() == 1);

        REQUIRE(source->edges[0].source == source.get());
        REQUIRE(source->edges[0].target == target.get());
        REQUIRE(target->edges[0].source == source.get());
        REQUIRE(target->edges[0].target == target.get());
    }
}

/*
TEST_CASE("mergeNodes functionality (unified edges)", "[merge]") {
    auto nodeA = createTestNode(1, HabitatType::Distributary);
    auto nodeB = createTestNode(2, HabitatType::Distributary);
    auto neighbor1 = createTestNode(3, HabitatType::Distributary);
    auto neighbor2 = createTestNode(4, HabitatType::Nearshore);

    nodeA->x = 0.0f;
    nodeA->y = 0.0f;
    nodeA->area = 100.0f;
    nodeA->elev = 1.0f;
    nodeA->pathDist = 50.0f;

    nodeB->x = 10.0f;
    nodeB->y = 0.0f;
    nodeB->area = 200.0f;
    nodeB->elev = 3.0f;
    nodeB->pathDist = 70.0f;

    neighbor1->x = 20.0f;
    neighbor1->y = 0.0f;

    neighbor2->x = 5.0f;
    neighbor2->y = 10.0f;

    SECTION("Basic merge creates new node with combined properties") {
        MapNode *newNode = mergeNodes(nodeA.get(), nodeB.get());

        REQUIRE(newNode != nullptr);
        REQUIRE(newNode->area == 300.0f);
        REQUIRE(newNode->elev == 2.0f);
        REQUIRE(newNode->pathDist == 60.0f);
        REQUIRE(newNode->x == 5.0f);
        REQUIRE(newNode->y == 0.0f);
        REQUIRE(newNode->id == nodeA->id);
        REQUIRE(newNode->habitat == HabitatType::Distributary);

        delete newNode;
    }

    SECTION("Merge with single edge from nodeA to neighbor") {
        // Create edge: nodeA <-> neighbor1
        Edge edge1(nodeA.get(), neighbor1.get(), 10.0f);
        nodeA->edges.push_back(edge1);
        neighbor1->edges.push_back(edge1);

        MapNode *newNode = mergeNodes(nodeA.get(), nodeB.get());

        REQUIRE(newNode != nullptr);
        REQUIRE(newNode->edges.size() == 1);

        // Edge should connect newNode to neighbor1
        const Edge &edgeToNeighbor = newNode->edges[0];
        REQUIRE((edgeToNeighbor.source == newNode || edgeToNeighbor.target == newNode));
        REQUIRE((edgeToNeighbor.source == neighbor1.get() || edgeToNeighbor.target == neighbor1.get()));

        // Check that neighbor has the reciprocal edge
        REQUIRE(neighbor1->edges.size() == 1);
        REQUIRE((neighbor1->edges[0].source == newNode || neighbor1->edges[0].target == newNode));

        float expectedExtraLength = 5.0f;
        REQUIRE(edgeToNeighbor.length == Catch::Approx(10.0f + expectedExtraLength));

        delete newNode;
    }

    SECTION("Merge with edges from both nodeA and nodeB to different neighbors") {
        // Edge: nodeA <-> neighbor1
        Edge edge1(nodeA.get(), neighbor1.get(), 10.0f);
        nodeA->edges.push_back(edge1);
        neighbor1->edges.push_back(edge1);

        // Edge: nodeB <-> neighbor2
        Edge edge2(nodeB.get(), neighbor2.get(), 20.0f);
        nodeB->edges.push_back(edge2);
        neighbor2->edges.push_back(edge2);

        MapNode *newNode = mergeNodes(nodeA.get(), nodeB.get());

        REQUIRE(newNode != nullptr);
        REQUIRE(newNode->edges.size() == 2);

        // Verify both neighbors are connected to newNode
        bool hasNeighbor1 = false;
        bool hasNeighbor2 = false;
        for (const auto &edge : newNode->edges) {
            MapNode *other = edge.otherEnd(newNode);
            if (other == neighbor1.get()) {
                hasNeighbor1 = true;
            } else if (other == neighbor2.get()) {
                hasNeighbor2 = true;
            }
        }
        REQUIRE(hasNeighbor1);
        REQUIRE(hasNeighbor2);

        // Verify neighbors' reciprocal edges
        REQUIRE(neighbor1->edges.size() == 1);
        REQUIRE(neighbor1->edges[0].otherEnd(neighbor1.get()) == newNode);

        REQUIRE(neighbor2->edges.size() == 1);
        REQUIRE(neighbor2->edges[0].otherEnd(neighbor2.get()) == newNode);

        delete newNode;
    }

    SECTION("Merge excludes edges between the two merged nodes") {
        // Edge between nodeA and nodeB
        Edge edgeAB(nodeA.get(), nodeB.get(), 5.0f);
        nodeA->edges.push_back(edgeAB);
        nodeB->edges.push_back(edgeAB);

        // Edge from nodeA to neighbor1
        Edge edgeAN(nodeA.get(), neighbor1.get(), 10.0f);
        nodeA->edges.push_back(edgeAN);
        neighbor1->edges.push_back(edgeAN);

        MapNode *newNode = mergeNodes(nodeA.get(), nodeB.get());

        REQUIRE(newNode != nullptr);
        // Should only have one edge (to neighbor1), not to nodeB
        REQUIRE(newNode->edges.size() == 1);

        MapNode *other = newNode->edges[0].otherEnd(newNode);
        REQUIRE(other == neighbor1.get());
        REQUIRE(other != nodeB.get());

        delete newNode;
    }

    SECTION("Merge updates edge lengths for extra distance") {
        // Edge from nodeA to neighbor1
        Edge edge1(nodeA.get(), neighbor1.get(), 10.0f);
        nodeA->edges.push_back(edge1);
        neighbor1->edges.push_back(edge1);

        MapNode *newNode = mergeNodes(nodeA.get(), nodeB.get());

        REQUIRE(newNode != nullptr);

        const Edge &mergedEdge = newNode->edges[0];
        float expectedExtraLength = 5.0f; // distance between nodeA and nodeB, divided by 2
        float expectedNewLength = 10.0f + expectedExtraLength;
        REQUIRE(mergedEdge.length == Catch::Approx(expectedNewLength));

        delete newNode;
    }

    SECTION("Merge with complex network removes old edges from all neighbors") {
        // Create a small network:
        // neighbor1 <-> nodeA <-> neighbor2
        //               <-> nodeB
        // neighbor3 <-> nodeB
        auto neighbor3 = createTestNode(5);

        Edge edge1(neighbor1.get(), nodeA.get(), 10.0f);
        neighbor1->edges.push_back(edge1);
        nodeA->edges.push_back(edge1);

        Edge edge2(nodeA.get(), neighbor2.get(), 15.0f);
        nodeA->edges.push_back(edge2);
        neighbor2->edges.push_back(edge2);

        Edge edge3(nodeA.get(), nodeB.get(), 5.0f);
        nodeA->edges.push_back(edge3);
        nodeB->edges.push_back(edge3);

        Edge edge4(neighbor3.get(), nodeB.get(), 20.0f);
        neighbor3->edges.push_back(edge4);
        nodeB->edges.push_back(edge4);

        MapNode *newNode = mergeNodes(nodeA.get(), nodeB.get());

        REQUIRE(newNode != nullptr);

        // newNode should have edges to neighbor1, neighbor2, and neighbor3
        REQUIRE(newNode->edges.size() == 3);

        // Verify no edges point to old nodes
        for (const auto &edge : newNode->edges) {
            MapNode *other = edge.otherEnd(newNode);
            REQUIRE(other != nodeA.get());
            REQUIRE(other != nodeB.get());
        }

        // Verify all neighbors have correct reciprocal edges
        REQUIRE(neighbor1->edges.size() == 1);
        REQUIRE(neighbor1->edges[0].otherEnd(neighbor1.get()) == newNode);

        REQUIRE(neighbor2->edges.size() == 1);
        REQUIRE(neighbor2->edges[0].otherEnd(neighbor2.get()) == newNode);

        REQUIRE(neighbor3->edges.size() == 1);
        REQUIRE(neighbor3->edges[0].otherEnd(neighbor3.get()) == newNode);

        delete newNode;
        neighbor3.reset();
    }

    SECTION("Merge maintains graph consistency - all edges bidirectional") {
        // Create edges from nodeA and nodeB to neighbors
        Edge edge1(nodeA.get(), neighbor1.get(), 10.0f);
        nodeA->edges.push_back(edge1);
        neighbor1->edges.push_back(edge1);

        Edge edge2(nodeB.get(), neighbor2.get(), 20.0f);
        nodeB->edges.push_back(edge2);
        neighbor2->edges.push_back(edge2);

        MapNode *newNode = mergeNodes(nodeA.get(), nodeB.get());

        REQUIRE(newNode != nullptr);

        // Every edge in newNode should have a reciprocal in the other endpoint
        for (const auto &edge : newNode->edges) {
            MapNode *other = edge.otherEnd(newNode);
            bool foundReciprocal = false;
            for (const auto &otherEdge : other->edges) {
                if (otherEdge.source == edge.source && otherEdge.target == edge.target) {
                    foundReciprocal = true;
                    break;
                }
            }
            REQUIRE(foundReciprocal);
        }

        delete newNode;
    }
}
*/

TEST_CASE("readNodes functionality", "[load]") {
    SECTION("Valid sequential nodes") {
        std::string csvData = "node,xcoord,ycoord\n"
                              "1,524938.0,5361074.0\n"
                              "2,524942.7,5361856.0\n"
                              "3,524952.8,5362025.5\n";
        std::stringstream ss(csvData);
        std::vector<MapNode*> dest;

        bool success = readNodes(dest, ss);

        REQUIRE(success == true);
        REQUIRE(dest.size() == 4);
        CHECK(dest[0]->id == -1);
        CHECK(dest[1]->id == 1);
        CHECK(dest[1]->x == Catch::Approx(524938.0));
        CHECK(dest[1]->y == Catch::Approx(5361074.0));
        CHECK(dest[2]->id == 2);
        CHECK(dest[2]->x == Catch::Approx(524942.7));
        CHECK(dest[2]->y == Catch::Approx(5361856.0));
        CHECK(dest[3]->id == 3);
        CHECK(dest[3]->x == Catch::Approx(524952.8));
        CHECK(dest[3]->y == Catch::Approx(5362025.5));

        for (auto node : dest) delete node;
    }

    SECTION("Non-sequential IDs error check") {
        std::string csvData = "node,xcoord,ycoord\n"
                              "1,10.0,20.0\n"
                              "3,30.0,40.0\n";
        std::stringstream ss(csvData);
        std::vector<MapNode*> dest;

        bool success = readNodes(dest, ss);

        REQUIRE(success == false);

        for (auto node : dest) delete node;
    }

    SECTION("IDs not starting with 1 error check") {
        std::string csvData = "node,xcoord,ycoord\n"
                              "2,10.0,20.0\n";
        std::stringstream ss(csvData);
        std::vector<MapNode*> dest;

        bool success = readNodes(dest, ss);

        REQUIRE(success == false);

        for (auto node : dest) delete node;
    }

    SECTION("Empty file error check") {
        std::string csvData = "";
        std::stringstream ss(csvData);
        std::vector<MapNode*> dest;

        bool success = readNodes(dest, ss);

        REQUIRE(success == false);
        REQUIRE(dest.empty());
    }

    SECTION("Dummy node and index matching") {
        std::string csvData = "node,xcoord,ycoord\n"
                              "1,10.0,20.0\n"
                              "2,30.0,40.0\n"
                              "3,50.0,60.0\n";
        std::stringstream ss(csvData);
        std::vector<MapNode*> dest;

        bool success = readNodes(dest, ss);

        REQUIRE(success == true);
        REQUIRE(dest.size() == 4);
        CHECK(dest[0]->id == -1);

        // Verify that node ids match the node index after the dummy
        for (size_t i = 1; i < dest.size(); ++i) {
            CHECK(dest[i]->id == static_cast<int>(i));
        }

        for (auto node : dest) delete node;
    }
}

TEST_CASE("readGeometry functionality", "[load]") {
    SECTION("Valid geometry updates areas") {
        std::vector<MapNode*> dest;
        dest.push_back(new MapNode(-1, 0, 0)); // Dummy
        dest.push_back(new MapNode(1, 100.0f, 200.0f));
        dest.push_back(new MapNode(2, 300.0f, 400.0f));
        
        dest[1]->area = 0.0f;
        dest[2]->area = 0.0f;

        std::string csvData = "node,x,y,area\n"
                              "1,100.0,200.0,50.5\n"
                              "2,300.0,400.0,75.2\n";
        std::stringstream ss(csvData);

        bool success = readGeometry(dest, ss);

        REQUIRE(success == true);
        CHECK(dest[1]->area == Catch::Approx(50.5f));
        CHECK(dest[2]->area == Catch::Approx(75.2f));

        for (auto node : dest) delete node;
    }

    SECTION("Empty geometry file error check") {
        std::vector<MapNode*> dest;
        dest.push_back(new MapNode(-1, 0, 0));
        
        std::string csvData = "";
        std::stringstream ss(csvData);

        bool success = readGeometry(dest, ss);

        REQUIRE(success == false);

        for (auto node : dest) delete node;
    }

    SECTION("Bad geometry data (too few columns)") {
        std::vector<MapNode*> dest;
        dest.push_back(new MapNode(-1, 0, 0));
        dest.push_back(new MapNode(1, 100.0, 200.0));
        
        std::string csvData = "node,x,y,area\n"
                              "1,100.0,200.0\n"; // Missing area
        std::stringstream ss(csvData);

        bool success = readGeometry(dest, ss);

        REQUIRE(success == false);

        for (auto node : dest) delete node;
    }

    SECTION("Node ID out of range") {
        std::vector<MapNode*> dest;
        dest.push_back(new MapNode(-1, 0, 0));
        dest.push_back(new MapNode(1, 100.0, 200.0));
        
        std::string csvData = "node,x,y,area\n"
                              "2,200.0,300.0,50.0\n"; // ID 2 is out of range (max 1)
        std::stringstream ss(csvData);

        bool success = readGeometry(dest, ss);

        REQUIRE(success == false);

        for (auto node : dest) delete node;
    }

    SECTION("Coordinate mismatch error check") {
        std::vector<MapNode*> dest;
        dest.push_back(new MapNode(-1, 0, 0));
        dest.push_back(new MapNode(1, 100.0, 200.0));
        
        std::string csvData = "node,x,y,area\n"
                              "1,101.0,200.0,50.0\n"; // x is 101, but node 1 has x=100
        std::stringstream ss(csvData);

        bool success = readGeometry(dest, ss);

        REQUIRE(success == false);

        for (auto node : dest) delete node;
    }
}

TEST_CASE("readEdges functionality", "[load][edges]") {
    std::vector<MapNode*> nodes;
    // dummy at 0
    nodes.push_back(new MapNode(-1, 0.0f, 0.0f));
    nodes.push_back(new MapNode(1, 10.0f, 20.0f));
    nodes.push_back(new MapNode(2, 30.0f, 40.0f));
    nodes.push_back(new MapNode(3, 50.0f, 60.0f));

    SECTION("Valid edges file") {
        std::stringstream ss;
        ss << "node_a,node_b,distance" << std::endl;
        ss << "1,2,100.0" << std::endl;
        ss << "2,3,200.0" << std::endl;

        bool result = readEdges(nodes, ss);
        REQUIRE(result == true);
        REQUIRE(nodes[1]->edges.size() == 1);
        REQUIRE(nodes[2]->edges.size() == 2);
        REQUIRE(nodes[3]->edges.size() == 1);

        CHECK(nodes[1]->edges[0].length == Catch::Approx(100.0f));
        CHECK(nodes[3]->edges[0].length == Catch::Approx(200.0f));
        CHECK(nodes[1]->edges[0].otherEnd(nodes[1]) == nodes[2]);
        CHECK(nodes[3]->edges[0].otherEnd(nodes[3]) == nodes[2]);
    }

    SECTION("Duplicate edges") {
        std::stringstream ss;
        ss << "node_a,node_b,distance" << std::endl;
        ss << "1,2,100.0" << std::endl;
        ss << "1,2,100.0" << std::endl; // Duplicate

        bool result = readEdges(nodes, ss);
        REQUIRE(result == true);
        REQUIRE(nodes[1]->edges.size() == 1);
        REQUIRE(nodes[2]->edges.size() == 1);
    }

    SECTION("Effective duplicate edges") {
        std::stringstream ss;
        ss << "node_a,node_b,distance" << std::endl;
        ss << "1,2,100.0" << std::endl;
        ss << "2,1,100.0" << std::endl; // Effective Duplicate

        bool result = readEdges(nodes, ss);
        REQUIRE(result == true);
        REQUIRE(nodes[1]->edges.size() == 1);
        REQUIRE(nodes[2]->edges.size() == 1);
    }

    SECTION("Inconsistent edge state (Manual simulation)") {
        // Manually inject an edge into node 2 only
        MapNode* node1 = nodes[1];
        MapNode* node2 = nodes[2];
        Edge e(node1, node2, 100.0f);
        node2->edges.push_back(e);

        std::stringstream ss;
        ss << "node_a,node_b,distance" << std::endl;
        ss << "1,2,100.0" << std::endl; // Should be rejected because node 2 already has it

        bool result = readEdges(nodes, ss);
        REQUIRE(result == true);
        // node 1 should still be empty if validation worked for both nodes
        CHECK(node1->edges.empty());
        // node 2 should still have only the manual one
        REQUIRE(node2->edges.size() == 1);
    }

    SECTION("Self-loop edge") {
        std::stringstream ss;
        ss << "node_a,node_b,distance" << std::endl;
        ss << "1,1,100.0" << std::endl;

        bool result = readEdges(nodes, ss);
        REQUIRE(result == true);
        REQUIRE(nodes[1]->edges.empty());
    }

    SECTION("Out of range node IDs") {
        std::stringstream ss;
        ss << "node_a,node_b,distance" << std::endl;
        ss << "1,4,100.0" << std::endl;

        bool result = readEdges(nodes, ss);
        REQUIRE(result == true);
        REQUIRE(nodes[1]->edges.empty());
    }

    // Cleanup
    for (auto node : nodes) {
        delete node;
    }
}

TEST_CASE("readNodeHabitatTypes functionality", "[load]") {
    std::vector<MapNode*> nodes;
    // dummy at 0
    nodes.push_back(new MapNode(-1, 0.0f, 0.0f));
    nodes.push_back(new MapNode(1, 10.0f, 20.0f));
    nodes.push_back(new MapNode(2, 30.0f, 40.0f));

    SECTION("Valid habitat updates") {
        nodes[1]->habitat = Habitat(HabitatType::OpenWater);
        nodes[2]->habitat = Habitat(HabitatType::OpenWater);

        std::stringstream ss;
        ss << "node,habitat" << std::endl;
        ss << "1,blind channel" << std::endl;
        ss << "2,distributary" << std::endl;

        bool result = readNodeHabitatTypes(nodes, ss);
        REQUIRE(result == true);
        REQUIRE(nodes[1]->habitat == HabitatType::BlindChannel);
        REQUIRE(nodes[2]->habitat == HabitatType::Distributary);
    }

    SECTION("Empty habitat file") {
        std::stringstream ss("");
        bool result = readNodeHabitatTypes(nodes, ss);
        REQUIRE(result == false);
    }

    SECTION("Only header in habitat file") {
        std::stringstream ss("node,habitat\n");
        bool result = readNodeHabitatTypes(nodes, ss);
        REQUIRE(result == true);
    }

    SECTION("Bad habitat data (too few columns)") {
        nodes[1]->habitat = Habitat(HabitatType::OpenWater);
        std::stringstream ss;
        ss << "node,habitat" << std::endl;
        ss << "1" << std::endl; // Missing second column

        bool result = readNodeHabitatTypes(nodes, ss);
        REQUIRE(result == false);
        REQUIRE(nodes[1]->habitat == HabitatType::OpenWater); // Should remain unchanged
    }

    SECTION("Node ID out of range") {
        nodes[1]->habitat = Habitat(HabitatType::OpenWater);
        std::stringstream ss;
        ss << "node,habitat" << std::endl;
        ss << "3,nearshore" << std::endl; // ID 3 is out of range (max index 2)

        bool result = readNodeHabitatTypes(nodes, ss);
        REQUIRE(result == false);
        REQUIRE(nodes[1]->habitat == HabitatType::OpenWater);
    }

    SECTION("Unknown habitat type") {
        nodes[1]->habitat = Habitat(HabitatType::OpenWater);
        std::stringstream ss;
        ss << "node,habitat" << std::endl;
        ss << "1,magical forest" << std::endl;

        bool result = readNodeHabitatTypes(nodes, ss);
        REQUIRE(result == false);
        REQUIRE(nodes[1]->habitat == HabitatType::OpenWater);
    }

    // Cleanup
    for (auto node : nodes) {
        delete node;
    }
}

TEST_CASE("loadDistribHydro reads time series by NetCDF position and skips invalid nodes", "[load]") {
    constexpr size_t timeCount = 3;
    constexpr size_t nodeCount = 6;
    const std::vector<int> ids{42, NC_FILL_INT, 7, 100, 8, 200};
    const std::vector<float> x{10.0f, 20.0f, NC_FILL_FLOAT, 40.0f, 50.0f, 60.0f};
    const std::vector<float> y{11.0f, 21.0f, 31.0f, 41.0f, NC_FILL_FLOAT, 61.0f};
    std::array<std::vector<float>, 6> series;

    for (size_t variableIndex = 0; variableIndex < series.size() - 1; ++variableIndex) {
        series[variableIndex].resize(timeCount * nodeCount);
        for (size_t time = 0; time < timeCount; ++time) {
            for (size_t position = 0; position < nodeCount; ++position) {
                const bool invalidNode = position == 1 || position == 2 || position == 4;
                series[variableIndex][time * nodeCount + position] = invalidNode
                    ? NC_FILL_FLOAT
                    : static_cast<float>((variableIndex + 1) * 1000 + time * 100 + position);
            }
        }
    }
    series[5].resize(timeCount * nodeCount);
    for (size_t time = 0; time < timeCount; ++time) {
        for (size_t position = 0; position < nodeCount; ++position) {
            const bool invalidNode = position == 1 || position == 2 || position == 4;
            series[5][time * nodeCount + position] = invalidNode
                ? -1.0f
                : static_cast<float>((time + position) % 2);
        }
    }
    series[0][1 * nodeCount + 5] = NC_FILL_FLOAT;
    series[5][1 * nodeCount + 5] = -1.0f;

    TemporaryHydroFile fixture;
    writeHydroFixture(fixture.path(), ids, x, y, series, timeCount);
    std::string flowPath = fixture.path().string();
    std::vector<DistribHydroNode> nodes;
    std::ostringstream output;
    {
        CoutRedirect redirect(output);
        loadDistribHydro(flowPath, nodes);
    }

    REQUIRE(nodes.size() == 3);
    REQUIRE(nodes[0].id == 42);
    REQUIRE(nodes[1].id == 100);
    REQUIRE(nodes[2].id == 200);
    REQUIRE(nodes[0].x == Catch::Approx(10.0f));
    REQUIRE(nodes[1].x == Catch::Approx(40.0f));
    REQUIRE(nodes[2].x == Catch::Approx(60.0f));
    REQUIRE(nodes[0].y == Catch::Approx(11.0f));
    REQUIRE(nodes[1].y == Catch::Approx(41.0f));
    REQUIRE(nodes[2].y == Catch::Approx(61.0f));

    const std::array<std::vector<float> DistribHydroNode::*, 5> members{
        &DistribHydroNode::us,
        &DistribHydroNode::vs,
        &DistribHydroNode::wses,
        &DistribHydroNode::temps,
        &DistribHydroNode::salinity
    };
    const std::array<size_t, 3> sourcePositions{0, 3, 5};
    for (size_t nodeIndex = 0; nodeIndex < nodes.size(); ++nodeIndex) {
        for (size_t variableIndex = 0; variableIndex < members.size(); ++variableIndex) {
            const auto &values = nodes[nodeIndex].*members[variableIndex];
            REQUIRE(values.size() == timeCount);
            for (size_t time = 0; time < timeCount; ++time) {
                const float expected = variableIndex == 0 && nodeIndex == 2 && time == 1
                    ? series[variableIndex][sourcePositions[nodeIndex]]
                    : series[variableIndex][time * nodeCount + sourcePositions[nodeIndex]];
                REQUIRE(values[time] == Catch::Approx(expected));
            }
        }
        for (size_t time = 0; time < timeCount; ++time) {
            const float expectedWetness = nodeIndex == 2 && time == 1
                ? series[5][sourcePositions[nodeIndex]]
                : series[5][time * nodeCount + sourcePositions[nodeIndex]];
            REQUIRE(nodes[nodeIndex].is_wet[time] == (expectedWetness != 0.0f));
        }
    }

    const std::string diagnostics = output.str();
    REQUIRE(diagnostics.find("missing hydro ID at NetCDF position 1") != std::string::npos);
    REQUIRE(diagnostics.find("missing geo 'x' for hydro ID 7 at NetCDF position 2") != std::string::npos);
    REQUIRE(diagnostics.find("missing geo 'y' for hydro ID 8 at NetCDF position 4") != std::string::npos);
    REQUIRE(diagnostics.find("hydro ID: 200, NetCDF position: 5") != std::string::npos);
    REQUIRE(diagnostics.find("hydro ID: 200, NetCDF position: 5 at step 1") != std::string::npos);
    REQUIRE(diagnostics.find("internal node index") == std::string::npos);
}

TEST_CASE("removeSkippedHydroNodes compacts nodes directly", "[load]") {
    const auto createNodes = [](size_t count) {
        std::vector<DistribHydroNode> nodes;
        for (size_t position = 0; position < count; ++position) {
            const unsigned id = static_cast<unsigned>(100 + position);
            nodes.emplace_back(id);
            auto &node = nodes.back();
            node.x = static_cast<float>(id);
            node.y = static_cast<float>(id + 1);
            node.us = {static_cast<float>(id + 2), static_cast<float>(id + 3)};
            node.vs = {static_cast<float>(id + 4), static_cast<float>(id + 5)};
            node.wses = {static_cast<float>(id + 6), static_cast<float>(id + 7)};
            node.temps = {static_cast<float>(id + 8), static_cast<float>(id + 9)};
            node.salinity = {static_cast<float>(id + 10), static_cast<float>(id + 11)};
            node.is_wet = {position % 2 == 0, position % 2 != 0};
        }
        return nodes;
    };

    SECTION("empty input") {
        std::vector<DistribHydroNode> nodes;
        removeSkippedHydroNodes(nodes, {});
        REQUIRE(nodes.empty());
    }

    SECTION("no nodes skipped") {
        auto nodes = createNodes(3);
        removeSkippedHydroNodes(nodes, {false, false, false});

        REQUIRE(nodes.size() == 3);
        REQUIRE(nodes[0].id == 100);
        REQUIRE(nodes[1].id == 101);
        REQUIRE(nodes[2].id == 102);
        REQUIRE(nodes[1].x == Catch::Approx(101.0f));
        REQUIRE(nodes[1].y == Catch::Approx(102.0f));
        REQUIRE(nodes[1].us == std::vector<float>{103.0f, 104.0f});
        REQUIRE(nodes[1].vs == std::vector<float>{105.0f, 106.0f});
        REQUIRE(nodes[1].wses == std::vector<float>{107.0f, 108.0f});
        REQUIRE(nodes[1].temps == std::vector<float>{109.0f, 110.0f});
        REQUIRE(nodes[1].salinity == std::vector<float>{111.0f, 112.0f});
        REQUIRE(nodes[1].is_wet == std::vector<bool>{false, true});
    }

    SECTION("all nodes skipped") {
        auto nodes = createNodes(3);
        removeSkippedHydroNodes(nodes, {true, true, true});
        REQUIRE(nodes.empty());
    }

    SECTION("leading, consecutive middle, and trailing nodes skipped") {
        auto nodes = createNodes(7);
        removeSkippedHydroNodes(nodes, {true, false, true, true, false, false, true});

        REQUIRE(nodes.size() == 3);
        REQUIRE(nodes[0].id == 101);
        REQUIRE(nodes[1].id == 104);
        REQUIRE(nodes[2].id == 105);
        REQUIRE(nodes[0].x == Catch::Approx(101.0f));
        REQUIRE(nodes[0].us == std::vector<float>{103.0f, 104.0f});
        REQUIRE(nodes[1].salinity == std::vector<float>{114.0f, 115.0f});
        REQUIRE(nodes[2].is_wet == std::vector<bool>{false, true});
    }
}

TEST_CASE("loadDistribHydro accepts zero-based and one-based IDs", "[load]") {
    constexpr size_t timeCount = 2;
    constexpr size_t nodeCount = 3;
    const std::vector<float> x{1.0f, 2.0f, 3.0f};
    const std::vector<float> y{4.0f, 5.0f, 6.0f};
    std::array<std::vector<float>, 6> series;
    for (size_t variableIndex = 0; variableIndex < series.size() - 1; ++variableIndex) {
        series[variableIndex].resize(timeCount * nodeCount);
        for (size_t time = 0; time < timeCount; ++time) {
            for (size_t position = 0; position < nodeCount; ++position) {
                series[variableIndex][time * nodeCount + position] =
                    static_cast<float>(variableIndex * 100 + time * 10 + position);
            }
        }
    }
    series[5].resize(timeCount * nodeCount);
    for (size_t time = 0; time < timeCount; ++time) {
        for (size_t position = 0; position < nodeCount; ++position) {
            series[5][time * nodeCount + position] = static_cast<float>((time + position) % 2);
        }
    }

    for (const std::vector<int> &ids : {std::vector<int>{0, 1, 2}, std::vector<int>{1, 2, 3}}) {
        TemporaryHydroFile fixture;
        writeHydroFixture(fixture.path(), ids, x, y, series, timeCount);
        std::string flowPath = fixture.path().string();
        std::vector<DistribHydroNode> nodes;
        loadDistribHydro(flowPath, nodes);

        REQUIRE(nodes.size() == nodeCount);
        for (size_t position = 0; position < nodeCount; ++position) {
            REQUIRE(nodes[position].id == static_cast<unsigned>(ids[position]));
            REQUIRE(nodes[position].us[0] == Catch::Approx(series[0][position]));
            REQUIRE(nodes[position].us[1] == Catch::Approx(series[0][nodeCount + position]));
            REQUIRE(nodes[position].is_wet[0] == (series[5][position] != 0.0f));
            REQUIRE(nodes[position].is_wet[1] == (series[5][nodeCount + position] != 0.0f));
        }
    }
}

TEST_CASE("loadDistribHydro converts nonbinary wetness to wet and reports it", "[load]") {
    constexpr size_t timeCount = 3;
    constexpr size_t nodeCount = 2;
    const std::vector<int> ids{10, 20};
    const std::vector<float> x{1.0f, 2.0f};
    const std::vector<float> y{3.0f, 4.0f};
    std::array<std::vector<float>, 6> series;
    for (size_t variableIndex = 0; variableIndex < series.size() - 1; ++variableIndex) {
        series[variableIndex].assign(timeCount * nodeCount, static_cast<float>(variableIndex + 1));
    }
    series[5] = {0.0f, 1.0f, 2.0f, -2.0f, -1.0f, -1.0f};

    TemporaryHydroFile fixture;
    writeHydroFixture(fixture.path(), ids, x, y, series, timeCount);
    std::string flowPath = fixture.path().string();
    std::vector<DistribHydroNode> nodes;
    std::ostringstream output;
    {
        CoutRedirect redirect(output);
        loadDistribHydro(flowPath, nodes);
    }

    REQUIRE(nodes.size() == nodeCount);
    REQUIRE(nodes[0].is_wet == std::vector<bool>{false, true, true});
    REQUIRE(nodes[1].is_wet == std::vector<bool>{true, true, true});

    const std::string diagnostics = output.str();
    REQUIRE(diagnostics.find("Non-binary is_wet value 2 at timestep 1, hydro ID 10, NetCDF position 0; treating as wet.") != std::string::npos);
    REQUIRE(diagnostics.find("Non-binary is_wet value -2 at timestep 1, hydro ID 20, NetCDF position 1; treating as wet.") != std::string::npos);
    REQUIRE(diagnostics.find("Non-binary is_wet value -1") == std::string::npos);
    REQUIRE(diagnostics.find("Non-binary is_wet value 2 at timestep 2") == std::string::npos);
}

TEST_CASE("loadDistribHydro rejects an all-missing wetness series", "[load]") {
    constexpr size_t timeCount = 2;
    const std::vector<int> ids{10};
    const std::vector<float> x{1.0f};
    const std::vector<float> y{3.0f};
    std::array<std::vector<float>, 6> series;
    for (size_t variableIndex = 0; variableIndex < series.size() - 1; ++variableIndex) {
        series[variableIndex].assign(timeCount, static_cast<float>(variableIndex + 1));
    }
    series[5] = {-1.0f, -1.0f};

    TemporaryHydroFile fixture;
    writeHydroFixture(fixture.path(), ids, x, y, series, timeCount);
    std::string flowPath = fixture.path().string();
    std::vector<DistribHydroNode> nodes;

    REQUIRE_THROWS_AS(loadDistribHydro(flowPath, nodes), AllMissingValuesException);
}

TEST_CASE("loadDistribHydro requires an empty output vector", "[load]") {
    std::string flowPath = "file-does-not-need-to-exist.nc";
    std::vector<DistribHydroNode> nodes;
    nodes.emplace_back(77);

    REQUIRE_THROWS_AS(loadDistribHydro(flowPath, nodes), std::invalid_argument);
    REQUIRE(nodes.size() == 1);
    REQUIRE(nodes[0].id == 77);
    REQUIRE(nodes[0].us.empty());
}

TEST_CASE("HydroModel validates initial offset and available records", "[load][hydro]") {
    constexpr size_t timeCount = 2;
    const std::vector<int> ids{10};
    const std::vector<float> x{1.0f};
    const std::vector<float> y{3.0f};
    std::array<std::vector<float>, 6> series;
    for (size_t variableIndex = 0; variableIndex < series.size(); ++variableIndex) {
        series[variableIndex] = {static_cast<float>(variableIndex), static_cast<float>(variableIndex + 1)};
    }

    TemporaryHydroFile fixture;
    writeHydroFixture(fixture.path(), ids, x, y, series, timeCount);
    const std::string flowPath = fixture.path().string();

    HydroModel hydroModel(flowPath, 1);
    REQUIRE(hydroModel.getTime() == 1);
    REQUIRE_THROWS_AS(hydroModel.updateTime(1), std::runtime_error);
    REQUIRE(hydroModel.getTime() == 2);
    REQUIRE_THROWS_AS(([&] { HydroModel invalidModel(flowPath, 2); }()), std::runtime_error);
}

TEST_CASE("loadMap child disconnected fixture", "[.load-map-child]") {
    static TemporaryMapFiles files(true);
    MapNodesOwner map;
    std::vector<DistribHydroNode> hydroNodes;
    loadMapFromTestFiles(files, map.nodes, hydroNodes);
}

TEST_CASE("loadMap child hydro failure fixture", "[.load-map-child]") {
    static TemporaryMapFiles files(false);
    MapNodesOwner map;
    std::vector<DistribHydroNode> hydroNodes;
    loadMapFromTestFiles(files, map.nodes, hydroNodes, 1000.0f);
}

TEST_CASE("loadMap child connected fixture", "[.load-map-child]") {
    static TemporaryMapFiles files(false);
    MapNodesOwner map;
    std::vector<DistribHydroNode> hydroNodes;
    loadMapFromTestFiles(files, map.nodes, hydroNodes);
}

TEST_CASE("loadMap child stalled fixture", "[.load-map-child]") {
    std::cout << "Stalled child fixture started" << std::endl;
    std::this_thread::sleep_for(std::chrono::seconds(30));
}

TEST_CASE("loadMap child process captures output and times out", "[load]") {
    const ChildProcessResult completed = loadMapInChildProcess("loadMap child connected fixture");
    REQUIRE_FALSE(completed.timedOut);
    REQUIRE(completed.exitCode == 0);
    REQUIRE(completed.output.find("Finished loading map") != std::string::npos);

    const ChildProcessResult stalled = loadMapInChildProcess("loadMap child stalled fixture", std::chrono::seconds(1));
    REQUIRE(stalled.timedOut);
    REQUIRE(stalled.output.find("Stalled child fixture started") != std::string::npos);
}

TEST_CASE("loadMap rejects disconnected nodes before hydro assignment", "[load]") {
    const ChildProcessResult result = loadMapInChildProcess("loadMap child disconnected fixture");

    REQUIRE_FALSE(result.timedOut);
    REQUIRE(result.exitCode != 0);
    REQUIRE(result.output.find("Found 2 map nodes disconnected from all recruit points") != std::string::npos);
    REQUIRE(result.output.find("Finished loading map") == std::string::npos);
}

TEST_CASE("loadMap continues hydro assignment for connected nodes", "[load]") {
    TemporaryMapFiles files(false);
    MapNodesOwner map;
    std::vector<DistribHydroNode> hydroNodes;

    loadMapFromTestFiles(files, map.nodes, hydroNodes);

    REQUIRE(map.nodes.size() == 3);
    REQUIRE(hydroNodes.size() == 1);
    REQUIRE(map.nodes[1]->nearestHydroNode == &hydroNodes[0]);
    REQUIRE(map.nodes[1]->hydroNodeDistance == 0.0f);
    REQUIRE(map.nodes[2]->nearestHydroNode == &hydroNodes[0]);
}

TEST_CASE("MapNode initializes primary hydro mapping metadata", "[load][hydro-mapping]") {
    MapNode locationNode(1, 0.0f, 0.0f);
    auto habitatNode = createTestNode();

    REQUIRE(locationNode.mapNodeSourceForSharedHydro == nullptr);
    REQUIRE(habitatNode->mapNodeSourceForSharedHydro == nullptr);
}

TEST_CASE("exact hydro matches may be shared and choose the nearest vector entry", "[load][hydro-mapping]") {
    MapNodesOwner map;
    MapNode *firstMapNode = addOwnedMapNode(map, 1, 0.0f, 0.0f);
    MapNode *secondMapNode = addOwnedMapNode(map, 2, 1.5f, 0.0f);
    std::vector<DistribHydroNode> hydroNodes;
    addHydroNode(hydroNodes, 900, 0.5f);
    addHydroNode(hydroNodes, 2, -0.5f);

    assignHydroNodesToMapNodes(map.nodes, hydroNodes);

    REQUIRE(firstMapNode->nearestHydroNode == &hydroNodes[0]);
    REQUIRE(secondMapNode->nearestHydroNode == &hydroNodes[0]);
    REQUIRE(firstMapNode->mapNodeSourceForSharedHydro == nullptr);
    REQUIRE(secondMapNode->mapNodeSourceForSharedHydro == nullptr);
    REQUIRE(firstMapNode->hydroNodeDistance == 0.0f);
    REQUIRE(secondMapNode->hydroNodeDistance == 0.0f);

    MapNodesOwner utmMap;
    MapNode *utmMapNode = addOwnedMapNode(utmMap, 1, 5000000.0f, 5000000.0f);
    std::vector<DistribHydroNode> utmHydroNodes;
    addHydroNode(utmHydroNodes, 1000,
                 std::nextafter(5000000.0f, std::numeric_limits<float>::infinity()), 5000000.0f);

    assignHydroNodesToMapNodes(utmMap.nodes, utmHydroNodes);

    REQUIRE(utmMapNode->nearestHydroNode == &utmHydroNodes[0]);
    REQUIRE(utmMapNode->hydroNodeDistance == 0.0f);
}

TEST_CASE("exact hydro matches cannot be displaced by nearby matches", "[load][hydro-mapping]") {
    MapNodesOwner map;
    MapNode *exactMapNode = addOwnedMapNode(map, 1, 0.0f, 0.0f);
    MapNode *nearbyMapNode = addOwnedMapNode(map, 2, 30.0f, 0.0f);
    connectMapNodes(exactMapNode, nearbyMapNode, 1.0f);
    std::vector<DistribHydroNode> hydroNodes;
    addHydroNode(hydroNodes, 900, 1.0f);
    addHydroNode(hydroNodes, 2, 80.0f);

    assignHydroNodesToMapNodes(map.nodes, hydroNodes);

    REQUIRE(exactMapNode->nearestHydroNode == &hydroNodes[0]);
    REQUIRE(nearbyMapNode->nearestHydroNode == &hydroNodes[1]);
    REQUIRE(exactMapNode->mapNodeSourceForSharedHydro == nullptr);
    REQUIRE(nearbyMapNode->mapNodeSourceForSharedHydro == nullptr);
}

TEST_CASE("near hydro matching includes its 100 meter radius", "[load][hydro-mapping]") {
    MapNodesOwner boundaryMap;
    MapNode *boundaryNode = addOwnedMapNode(boundaryMap, 1, 0.0f, 0.0f);
    std::vector<DistribHydroNode> boundaryHydroNodes;
    addHydroNode(boundaryHydroNodes, 42, 100.0f);

    assignHydroNodesToMapNodes(boundaryMap.nodes, boundaryHydroNodes);

    REQUIRE(boundaryNode->nearestHydroNode == &boundaryHydroNodes[0]);

    MapNodesOwner outsideMap;
    MapNode *outsideNode = addOwnedMapNode(outsideMap, 1, 0.0f, 0.0f);
    std::vector<DistribHydroNode> outsideHydroNodes;
    addHydroNode(outsideHydroNodes, 42,
                 std::nextafter(100.0f, std::numeric_limits<float>::infinity()));

    REQUIRE_THROWS_AS(assignHydroNodesToMapNodes(outsideMap.nodes, outsideHydroNodes), std::runtime_error);
    REQUIRE(outsideNode->nearestHydroNode == nullptr);
}

TEST_CASE("near hydro ties choose the earliest hydro vector entry", "[load][hydro-mapping]") {
    MapNodesOwner map;
    MapNode *mapNode = addOwnedMapNode(map, 1, 0.0f, 0.0f);
    std::vector<DistribHydroNode> hydroNodes;
    addHydroNode(hydroNodes, 900, 2.0f);
    addHydroNode(hydroNodes, 2, -2.0f);

    assignHydroNodesToMapNodes(map.nodes, hydroNodes);

    REQUIRE(mapNode->nearestHydroNode == &hydroNodes[0]);
}

TEST_CASE("near hydro competition chooses the closest map node even when visited later", "[load][hydro-mapping]") {
    MapNodesOwner map;
    MapNode *fartherMapNode = addOwnedMapNode(map, 1, 15.0f, 0.0f);
    MapNode *closerMapNode = addOwnedMapNode(map, 2, 5.0f, 0.0f);
    connectMapNodes(fartherMapNode, closerMapNode, 2.0f);
    std::vector<DistribHydroNode> hydroNodes;
    addHydroNode(hydroNodes, 100, 0.0f);

    assignHydroNodesToMapNodes(map.nodes, hydroNodes);

    REQUIRE(closerMapNode->nearestHydroNode == &hydroNodes[0]);
    REQUIRE(closerMapNode->mapNodeSourceForSharedHydro == nullptr);
    REQUIRE(fartherMapNode->nearestHydroNode == &hydroNodes[0]);
    REQUIRE(fartherMapNode->mapNodeSourceForSharedHydro == closerMapNode);
    REQUIRE(fartherMapNode->hydroNodeDistance == 2.0f);
}

TEST_CASE("near hydro ties preserve map order and losing nodes do not retry", "[load][hydro-mapping]") {
    SECTION("equal candidate distances preserve map order") {
        MapNodesOwner map;
        MapNode *firstMapNode = addOwnedMapNode(map, 1, 0.0f, 0.0f);
        MapNode *secondMapNode = addOwnedMapNode(map, 2, 10.0f, 0.0f);
        connectMapNodes(firstMapNode, secondMapNode, 1.0f);
        std::vector<DistribHydroNode> hydroNodes;
        addHydroNode(hydroNodes, 100, 5.0f);

        assignHydroNodesToMapNodes(map.nodes, hydroNodes);

        REQUIRE(firstMapNode->mapNodeSourceForSharedHydro == nullptr);
        REQUIRE(secondMapNode->mapNodeSourceForSharedHydro == firstMapNode);
        REQUIRE(secondMapNode->nearestHydroNode == &hydroNodes[0]);
    }

    SECTION("losing map node does not select its second-closest hydro") {
        MapNodesOwner map;
        MapNode *winner = addOwnedMapNode(map, 1, 0.0f, 0.0f);
        MapNode *loser = addOwnedMapNode(map, 2, 10.0f, 0.0f);
        connectMapNodes(winner, loser, 2.0f);
        std::vector<DistribHydroNode> hydroNodes;
        addHydroNode(hydroNodes, 200, 20.0f);
        addHydroNode(hydroNodes, 100, 4.0f);

        assignHydroNodesToMapNodes(map.nodes, hydroNodes);

        REQUIRE(winner->nearestHydroNode == &hydroNodes[1]);
        REQUIRE(winner->mapNodeSourceForSharedHydro == nullptr);
        REQUIRE(loser->nearestHydroNode == &hydroNodes[1]);
        REQUIRE(loser->mapNodeSourceForSharedHydro == winner);
        REQUIRE(loser->nearestHydroNode != &hydroNodes[0]);
    }
}

TEST_CASE("secondary hydro matches follow the shortest graph distance", "[load][hydro-mapping]") {
    MapNodesOwner map;
    MapNode *firstPrimary = addOwnedMapNode(map, 1, 0.0f, 0.0f);
    MapNode *secondPrimary = addOwnedMapNode(map, 2, 100.0f, 0.0f);
    MapNode *intermediate = addOwnedMapNode(map, 3, 20.0f, 0.0f);
    MapNode *secondary = addOwnedMapNode(map, 4, 30.0f, 0.0f);
    MapNode *nextSecondary = addOwnedMapNode(map, 5, 40.0f, 0.0f);
    connectMapNodes(firstPrimary, intermediate, 1.0f);
    connectMapNodes(intermediate, secondary, 1.0f);
    connectMapNodes(secondPrimary, secondary, 0.75f);
    connectMapNodes(secondary, nextSecondary, 0.25f);

    std::vector<DistribHydroNode> hydroNodes;
    addHydroNode(hydroNodes, 900, 100.0f);
    addHydroNode(hydroNodes, 1, 0.0f);

    assignHydroNodesToMapNodes(map.nodes, hydroNodes);

    REQUIRE(firstPrimary->mapNodeSourceForSharedHydro == nullptr);
    REQUIRE(secondPrimary->mapNodeSourceForSharedHydro == nullptr);
    REQUIRE(firstPrimary->hydroNodeDistance == 0.0f);
    REQUIRE(secondPrimary->hydroNodeDistance == 0.0f);
    REQUIRE(secondary->nearestHydroNode == &hydroNodes[0]);
    REQUIRE(secondary->mapNodeSourceForSharedHydro == secondPrimary);
    REQUIRE(secondary->hydroNodeDistance == 0.75f);
    REQUIRE(nextSecondary->nearestHydroNode == &hydroNodes[0]);
    REQUIRE(nextSecondary->mapNodeSourceForSharedHydro == secondPrimary);
    REQUIRE(nextSecondary->hydroNodeDistance == 1.0f);
}

TEST_CASE("equal graph paths favor map order and zero-length edges preserve primaries", "[load][hydro-mapping]") {
    MapNodesOwner map;
    MapNode *firstPrimary = addOwnedMapNode(map, 1, 0.0f, 0.0f);
    MapNode *secondPrimary = addOwnedMapNode(map, 2, 100.0f, 0.0f);
    MapNode *tiedSecondary = addOwnedMapNode(map, 3, 50.0f, 0.0f);
    MapNode *zeroDistanceSecondary = addOwnedMapNode(map, 4, 200.0f, 0.0f);
    connectMapNodes(firstPrimary, secondPrimary, 0.0f);
    connectMapNodes(firstPrimary, tiedSecondary, 1.0f);
    connectMapNodes(secondPrimary, tiedSecondary, 1.0f);
    connectMapNodes(firstPrimary, zeroDistanceSecondary, 0.0f);

    std::vector<DistribHydroNode> hydroNodes;
    addHydroNode(hydroNodes, 900, 100.0f);
    addHydroNode(hydroNodes, 1, 0.0f);

    assignHydroNodesToMapNodes(map.nodes, hydroNodes);

    REQUIRE(firstPrimary->nearestHydroNode == &hydroNodes[1]);
    REQUIRE(secondPrimary->nearestHydroNode == &hydroNodes[0]);
    REQUIRE(firstPrimary->mapNodeSourceForSharedHydro == nullptr);
    REQUIRE(secondPrimary->mapNodeSourceForSharedHydro == nullptr);
    REQUIRE(tiedSecondary->nearestHydroNode == &hydroNodes[1]);
    REQUIRE(tiedSecondary->mapNodeSourceForSharedHydro == firstPrimary);
    REQUIRE(tiedSecondary->hydroNodeDistance == 1.0f);
    REQUIRE(zeroDistanceSecondary->nearestHydroNode == &hydroNodes[1]);
    REQUIRE(zeroDistanceSecondary->mapNodeSourceForSharedHydro == firstPrimary);
    REQUIRE(zeroDistanceSecondary->hydroNodeDistance == 0.0f);
}

TEST_CASE("hydro assignment rejects missing and unreachable primary matches", "[load][hydro-mapping]") {
    SECTION("empty map needs no assignment") {
        std::vector<MapNode *> map;
        std::vector<DistribHydroNode> hydroNodes;

        REQUIRE_NOTHROW(assignHydroNodesToMapNodes(map, hydroNodes));
        REQUIRE(map.empty());
    }

    SECTION("no viable primary clears previous mapping state") {
        MapNodesOwner map;
        MapNode *node = addOwnedMapNode(map, 1, 0.0f, 0.0f);
        std::vector<DistribHydroNode> hydroNodes;
        addHydroNode(hydroNodes, 1, 0.0f);

        assignHydroNodesToMapNodes(map.nodes, hydroNodes);
        REQUIRE(node->nearestHydroNode == &hydroNodes[0]);
        REQUIRE(node->hydroNodeDistance == 0.0f);

        hydroNodes[0].x = 1000.0f;

        REQUIRE_THROWS_AS(assignHydroNodesToMapNodes(map.nodes, hydroNodes), std::runtime_error);
        REQUIRE(node->nearestHydroNode == nullptr);
        REQUIRE(node->mapNodeSourceForSharedHydro == nullptr);
        REQUIRE(node->hydroNodeDistance == std::numeric_limits<float>::max());
    }

    SECTION("component without a primary is unreachable") {
        MapNodesOwner map;
        MapNode *primary = addOwnedMapNode(map, 1, 0.0f, 0.0f);
        MapNode *unreachable = addOwnedMapNode(map, 2, 1000.0f, 0.0f);
        std::vector<DistribHydroNode> hydroNodes;
        addHydroNode(hydroNodes, 10, 0.0f);

        REQUIRE_THROWS_AS(assignHydroNodesToMapNodes(map.nodes, hydroNodes), std::runtime_error);
        REQUIRE(primary->nearestHydroNode == &hydroNodes[0]);
        REQUIRE(unreachable->nearestHydroNode == nullptr);
    }
}

TEST_CASE("hydro assignment rejects invalid coordinates and edge lengths", "[load][hydro-mapping]") {
    SECTION("map coordinates must be finite") {
        MapNodesOwner map;
        addOwnedMapNode(map, 1, std::numeric_limits<float>::quiet_NaN(), 0.0f);
        std::vector<DistribHydroNode> hydroNodes;

        REQUIRE_THROWS_AS(assignHydroNodesToMapNodes(map.nodes, hydroNodes), std::invalid_argument);
    }

    SECTION("hydro coordinates must be finite") {
        MapNodesOwner map;
        addOwnedMapNode(map, 1, 0.0f, 0.0f);
        std::vector<DistribHydroNode> hydroNodes;
        addHydroNode(hydroNodes, 1, std::numeric_limits<float>::infinity());

        REQUIRE_THROWS_AS(assignHydroNodesToMapNodes(map.nodes, hydroNodes), std::invalid_argument);
    }

    SECTION("edge lengths must be nonnegative") {
        MapNodesOwner map;
        MapNode *first = addOwnedMapNode(map, 1, 0.0f, 0.0f);
        MapNode *second = addOwnedMapNode(map, 2, 1.0f, 0.0f);
        connectMapNodes(first, second, -1.0f);
        std::vector<DistribHydroNode> hydroNodes;
        addHydroNode(hydroNodes, 1, 0.0f);

        REQUIRE_THROWS_AS(assignHydroNodesToMapNodes(map.nodes, hydroNodes), std::invalid_argument);
    }

    SECTION("edge lengths must be finite") {
        MapNodesOwner map;
        MapNode *first = addOwnedMapNode(map, 1, 0.0f, 0.0f);
        MapNode *second = addOwnedMapNode(map, 2, 1.0f, 0.0f);
        connectMapNodes(first, second, std::numeric_limits<float>::infinity());
        std::vector<DistribHydroNode> hydroNodes;
        addHydroNode(hydroNodes, 1, 0.0f);

        REQUIRE_THROWS_AS(assignHydroNodesToMapNodes(map.nodes, hydroNodes), std::invalid_argument);
    }
}

TEST_CASE("loadMap reports hydro assignment failures before completing", "[load][hydro-mapping]") {
    const ChildProcessResult result = loadMapInChildProcess("loadMap child hydro failure fixture");

    REQUIRE_FALSE(result.timedOut);
    REQUIRE(result.exitCode != 0);
    REQUIRE(result.output.find("Hydro node assignment failed: No map node has a primary hydro match within 100 m.") !=
            std::string::npos);
    REQUIRE(result.output.find("Finished loading map") == std::string::npos);
}
