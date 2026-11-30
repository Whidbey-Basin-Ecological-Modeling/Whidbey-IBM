#include <iostream>
#include <fstream>
#include <string>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <cmath>
#include <cstdlib>
#include <limits>
#include <optional>
#include <queue>
#include <tuple>
#include <algorithm>
#include <chrono>
#include <stdexcept>
#include <netcdf>

#include "load.h"
#include "custom_exceptions.h"
#include "load_utils.h"
#include "hydro.h"
#include "initial_population.h"
#include "model_config_map.h"

// calculate distance between <x1, y1> and <x2, y2>
inline float distance(float x1, float y1, float x2, float y2) {
    float dx = x2 - x1;
    float dy = y2 - y1;
    return sqrt(dx*dx + dy*dy);
}

constexpr double exactHydroMatchRadiusMeters = 1.0;
constexpr double nearbyHydroMatchRadiusMeters = 100.0;

void removeSkippedHydroNodes(std::vector<DistribHydroNode> &nodes, const std::vector<bool> &skipNode) {
    size_t retainedNodeCount = 0;
    for (size_t sourcePosition = 0; sourcePosition < nodes.size(); ++sourcePosition) {
        if (skipNode[sourcePosition]) {
            continue;
        }
        if (retainedNodeCount != sourcePosition) {
            nodes[retainedNodeCount] = std::move(nodes[sourcePosition]);
        }
        ++retainedNodeCount;
    }
    while (nodes.size() > retainedNodeCount) {
        nodes.pop_back();
    }
}

void loadDistribHydro(std::string &flowPath, std::vector<DistribHydroNode> &nodesOut) {
    if (!nodesOut.empty()) {
        throw std::invalid_argument("nodesOut must be empty when loading hydro nodes");
    }

    netCDF::NcFile flowSourceFile(flowPath, netCDF::NcFile::FileMode::read);
    size_t nodeCount = flowSourceFile.getDim("node").getSize();
    size_t timeCount = flowSourceFile.getDim("time").getSize();
    std::cout << "Loading " << nodeCount << " hydro nodes and " << timeCount << " timesteps..." << std::endl;

    netCDF::NcVar nodeVar = flowSourceFile.getVar("node_index");
    netCDF::NcVar xVar = flowSourceFile.getVar("x");
    netCDF::NcVar yVar = flowSourceFile.getVar("y");
    netCDF::NcVar uVar = flowSourceFile.getVar("u");
    netCDF::NcVar vVar = flowSourceFile.getVar("v");
    netCDF::NcVar wseVar = flowSourceFile.getVar("zeta");
    netCDF::NcVar tempVar = flowSourceFile.getVar("temperature");
    netCDF::NcVar salinityVar = flowSourceFile.getVar("salinity");
    netCDF::NcVar wetVar = flowSourceFile.getVar("is_wet");

    std::vector<int> all_node(nodeCount);
    std::vector<float> all_x(nodeCount);
    std::vector<float> all_y(nodeCount);
    nodeVar.getVar(all_node.data());
    xVar.getVar(all_x.data());
    yVar.getVar(all_y.data());

    std::vector<std::string> error_log;
    std::vector<bool> skipNode(nodeCount, false);

    for (size_t i = 0; i < nodeCount; ++i) {
        nodesOut.emplace_back(all_node[i]);
        try {
            DistribHydroNode &node = nodesOut.back();
            node.x = all_x[i];
            node.y = all_y[i];
            validate_required_value(NetCDFVarFillAdapter(nodeVar), all_node[i], "Unrecoverable error: missing hydro ID at NetCDF position " + std::to_string(i));
            validate_required_value(NetCDFVarFillAdapter(xVar), node.x, "Unrecoverable error: missing geo 'x' for hydro ID " + std::to_string(node.id) + " at NetCDF position " + std::to_string(i));
            validate_required_value(NetCDFVarFillAdapter(yVar), node.y, "Unrecoverable error: missing geo 'y' for hydro ID " + std::to_string(node.id) + " at NetCDF position " + std::to_string(i));
        } catch (CustomExceptionWithMessage &e) {
            std::cout << std::endl;
            std::cout << "ERROR! " << e.what() << "; skipping hydro node at NetCDF position " << i << "..." << std::endl;
            std::cout << "Please fix this error in " << flowPath << std::endl << std::endl;
            skipNode[i] = true;
        }
    }

    auto processVar = [&](netCDF::NcVar &var, const std::string &name, auto accessor) {
        std::cout << "Loading bulk " << name << " data..." << std::endl;
        std::vector<float> buffer(timeCount * nodeCount);
        var.getVar(buffer.data());
        for (size_t sourcePosition = 0; sourcePosition < nodeCount; ++sourcePosition) {
            if (skipNode[sourcePosition]) {
                continue;
            }
            auto &node = nodesOut[sourcePosition];
            auto &vec = accessor(node);
            vec.resize(timeCount);
            for (size_t t = 0; t < timeCount; ++t) {
                vec[t] = buffer[t * nodeCount + sourcePosition];
            }
            const std::string nodeDescription = name + ", hydro ID: " + std::to_string(node.id) +
                                                ", NetCDF position: " + std::to_string(sourcePosition);
            fix_all_missing_values(timeCount, NetCDFVarFillAdapter(var), vec, nodeDescription, &error_log);
        }
    };

    auto processWetVar = [&] {
        std::cout << "Loading bulk is_wet data..." << std::endl;
        std::vector<float> buffer(timeCount * nodeCount);
        wetVar.getVar(buffer.data());
        const NetCDFVarFillAdapter fillAdapter(wetVar);
        bool fillActive;
        float missingIndicator;
        fillAdapter.getFillModeParameters(fillActive, &missingIndicator);

        for (size_t sourcePosition = 0; sourcePosition < nodeCount; ++sourcePosition) {
            if (skipNode[sourcePosition]) {
                continue;
            }
            auto &node = nodesOut[sourcePosition];
            std::vector<float> values(timeCount);
            for (size_t t = 0; t < timeCount; ++t) {
                const float value = buffer[t * nodeCount + sourcePosition];
                values[t] = value;
                if (!is_missing_indicator(value, missingIndicator) && value != 0.0f && value != 1.0f) {
                    std::cout << "ERROR! Non-binary is_wet value " << value << " at timestep " << t
                              << ", hydro ID " << node.id << ", NetCDF position " << sourcePosition
                              << "; treating as wet." << std::endl;
                }
            }

            const std::string nodeDescription = "is_wet, hydro ID: " + std::to_string(node.id) +
                                                ", NetCDF position: " + std::to_string(sourcePosition);
            fix_all_missing_values(timeCount, fillAdapter, values, nodeDescription, &error_log);
            node.is_wet.resize(timeCount);
            for (size_t t = 0; t < timeCount; ++t) {
                node.is_wet[t] = values[t] != 0.0f;
            }
        }
    };

    processVar(uVar, "u (hydro u velocity)", [](DistribHydroNode &n) -> std::vector<float>& { return n.us; });
    processVar(vVar, "v (hydro v velocity)", [](DistribHydroNode &n) -> std::vector<float>& { return n.vs; });
    processVar(wseVar, "wse (water surface elevation)", [](DistribHydroNode &n) -> std::vector<float>& { return n.wses; });
    processVar(tempVar, "temp (hydro temperature)", [](DistribHydroNode &n) -> std::vector<float>& { return n.temps; });
    processVar(salinityVar, "salinity", [](DistribHydroNode &n) -> std::vector<float>& { return n.salinity; });
    processWetVar();

    removeSkippedHydroNodes(nodesOut, skipNode);

    std::cout << "done loading hydro" << std::endl;
    if (error_log.size() > 0) {
        std::cout << "WARNINGS occurred while reading hydro data. Please fix:" << std::endl;
        for (const std::string &error : error_log) {
            std::cout << error << std::endl;
        }
        std::cout << std::endl;
    }
}

void resetHydroAssignmentState(const std::vector<MapNode *> &map) {
    for (MapNode *node : map) {
        if (node == nullptr) {
            throw std::invalid_argument("Map contains a null node.");
        }
        node->nearestHydroNode = nullptr;
        node->mapNodeSourceForSharedHydro = nullptr;
        node->hydroNodeDistance = std::numeric_limits<float>::max();
    }
}

void validateHydroAssignmentInput(
    const std::vector<MapNode *> &map,
    const std::vector<DistribHydroNode> &hydroNodes
) {
    std::unordered_map<MapNode *, size_t> mapOrder;
    mapOrder.reserve(map.size());
    for (size_t mapNodeIndex = 0; mapNodeIndex < map.size(); ++mapNodeIndex) {
        mapOrder.emplace(map[mapNodeIndex], mapNodeIndex);
    }
    for (size_t mapNodeIndex = 0; mapNodeIndex < map.size(); ++mapNodeIndex) {
        if (!std::isfinite(map[mapNodeIndex]->x) || !std::isfinite(map[mapNodeIndex]->y)) {
            throw std::invalid_argument("Map node coordinates must be finite.");
        }
        for (const Edge &edge : map[mapNodeIndex]->edges) {
            if (!std::isfinite(edge.length) || edge.length < 0.0f) {
                throw std::invalid_argument("Map edge lengths must be finite and nonnegative.");
            }
            if (edge.source != map[mapNodeIndex] && edge.target != map[mapNodeIndex]) {
                throw std::invalid_argument("Map node contains an edge that does not reference it.");
            }
            if (mapOrder.find(edge.otherEnd(map[mapNodeIndex])) == mapOrder.end()) {
                throw std::invalid_argument("Map edge references a node outside the assignment map.");
            }
        }
    }
    for (const DistribHydroNode &hydroNode : hydroNodes) {
        if (!std::isfinite(hydroNode.x) || !std::isfinite(hydroNode.y)) {
            throw std::invalid_argument("Hydro node coordinates must be finite.");
        }
    }
}

struct HydroNodeCandidate {
    size_t hydroNodeIndex;
    double distanceMeters;
};

struct MapNodeCandidate {
    MapNode *mapNode;
    double distanceMeters;
};

std::optional<HydroNodeCandidate> findClosestHydroNodeWithinRadius(
    const MapNode &mapNode,
    const std::vector<DistribHydroNode> &hydroNodes,
    double radiusMeters,
    const std::vector<bool> *excludedHydroNodes = nullptr
) {
    std::optional<HydroNodeCandidate> closestCandidate;
    for (size_t hydroNodeIndex = 0; hydroNodeIndex < hydroNodes.size(); ++hydroNodeIndex) {
        if (excludedHydroNodes != nullptr && (*excludedHydroNodes)[hydroNodeIndex]) {
            continue;
        }

        const double xDistance = static_cast<double>(hydroNodes[hydroNodeIndex].x) - mapNode.x;
        const double yDistance = static_cast<double>(hydroNodes[hydroNodeIndex].y) - mapNode.y;
        const double candidateDistanceMeters = std::hypot(xDistance, yDistance);
        if (candidateDistanceMeters <= radiusMeters &&
            (!closestCandidate || candidateDistanceMeters < closestCandidate->distanceMeters)) {
            closestCandidate = HydroNodeCandidate{hydroNodeIndex, candidateDistanceMeters};
        }
    }
    return closestCandidate;
}

void assignExactPrimaryHydroMatches(
    const std::vector<MapNode *> &map,
    std::vector<DistribHydroNode> &hydroNodes,
    std::vector<bool> &hydroNodesUsedByExactMatches,
    std::vector<MapNode *> &primaryNodes
) {
    for (MapNode *mapNode : map) {
        const std::optional<HydroNodeCandidate> candidate = findClosestHydroNodeWithinRadius(
            *mapNode,
            hydroNodes,
            exactHydroMatchRadiusMeters
        );
        if (!candidate) {
            continue;
        }

        mapNode->nearestHydroNode = &hydroNodes[candidate->hydroNodeIndex];
        mapNode->hydroNodeDistance = 0.0f;
        hydroNodesUsedByExactMatches[candidate->hydroNodeIndex] = true;
        primaryNodes.push_back(mapNode);
    }
}

void assignNearbyPrimaryHydroMatches(
    const std::vector<MapNode *> &map,
    std::vector<DistribHydroNode> &hydroNodes,
    const std::vector<bool> &hydroNodesUsedByExactMatches,
    std::vector<MapNode *> &primaryNodes
) {
    std::vector<std::optional<MapNodeCandidate>> winningMapNodes(hydroNodes.size());

    for (size_t mapNodeIndex = 0; mapNodeIndex < map.size(); ++mapNodeIndex) {
        MapNode *mapNode = map[mapNodeIndex];
        if (mapNode->nearestHydroNode != nullptr) {
            continue;
        }

        const std::optional<HydroNodeCandidate> hydroCandidate = findClosestHydroNodeWithinRadius(
            *mapNode,
            hydroNodes,
            nearbyHydroMatchRadiusMeters,
            &hydroNodesUsedByExactMatches
        );
        if (hydroCandidate) {
            const std::optional<MapNodeCandidate> winningMapNode = winningMapNodes[hydroCandidate->hydroNodeIndex];
            if (!winningMapNode || hydroCandidate->distanceMeters < winningMapNode->distanceMeters) {
                winningMapNodes[hydroCandidate->hydroNodeIndex] = MapNodeCandidate{mapNode, hydroCandidate->distanceMeters};
            }
        }
    }

    for (size_t hydroNodeIndex = 0; hydroNodeIndex < winningMapNodes.size(); ++hydroNodeIndex) {
        if (!winningMapNodes[hydroNodeIndex]) {
            continue;
        }

        MapNode *primaryMapNode = winningMapNodes[hydroNodeIndex]->mapNode;
        primaryMapNode->nearestHydroNode = &hydroNodes[hydroNodeIndex];
        primaryMapNode->hydroNodeDistance = 0.0f;
        primaryNodes.push_back(primaryMapNode);
    }
}

std::vector<MapNode *> makePrimaryHydroMatchAssignments(
    const std::vector<MapNode *> &map,
    std::vector<DistribHydroNode> &hydroNodes
) {
    resetHydroAssignmentState(map);
    if (map.empty()) {
        return {};
    }

    validateHydroAssignmentInput(map, hydroNodes);
    std::vector<bool> hydroNodesUsedByExactMatches(hydroNodes.size(), false);
    std::vector<MapNode *> primaryNodes;
    assignExactPrimaryHydroMatches(map, hydroNodes, hydroNodesUsedByExactMatches, primaryNodes);
    assignNearbyPrimaryHydroMatches(map, hydroNodes, hydroNodesUsedByExactMatches, primaryNodes);
    return primaryNodes;
}

struct DijkstraQueueEntry {
    double distance;
    size_t primaryOrder;
    MapNode *node;
    MapNode *primaryMapNode;
};

class DijkstraQueueEntryComparator {
public:
    bool operator()(const DijkstraQueueEntry &lhs, const DijkstraQueueEntry &rhs) const {
        if (lhs.distance != rhs.distance) {
            return lhs.distance > rhs.distance;
        }
        return lhs.primaryOrder > rhs.primaryOrder;
    }
};

using DijkstraMinQueue = std::priority_queue<
    DijkstraQueueEntry,
    std::vector<DijkstraQueueEntry>,
    DijkstraQueueEntryComparator
>;

void initializeDijkstraQueue(
    DijkstraMinQueue &dijkstraQueue,
    const std::vector<MapNode *> &initialNodes,
    const std::unordered_map<MapNode *, size_t> &mapOrder
) {
    for (MapNode *node : initialNodes) {
        const size_t primaryOrder = mapOrder.at(node);
        dijkstraQueue.push({0.0, primaryOrder, node, node});
    }
}

void assignRemainingMapNodesToHydroNodes(
    DijkstraMinQueue &dijkstraQueue,
    std::unordered_map<MapNode *, double> &bestDistances,
    const std::unordered_map<MapNode *, size_t> &mapOrder
) {
    while (!dijkstraQueue.empty()) {
        const DijkstraQueueEntry queueEntry = dijkstraQueue.top();
        dijkstraQueue.pop();
        MapNode *node = queueEntry.node;
        const MapNode *currentPrimary = node->mapNodeSourceForSharedHydro == nullptr
            ? node
            : node->mapNodeSourceForSharedHydro;

        if (queueEntry.distance != bestDistances.at(node) || currentPrimary != queueEntry.primaryMapNode) {
            continue;
        }

        for (const Edge &edge : node->edges) {
            MapNode *neighbor = edge.otherEnd(node);
            const bool neighborIsPrimary = neighbor->nearestHydroNode != nullptr &&
                                           neighbor->mapNodeSourceForSharedHydro == nullptr;
            if (neighborIsPrimary) {
                continue;
            }

            const double neighborDistance = queueEntry.distance + edge.length;
            if (!std::isfinite(neighborDistance) ||
                neighborDistance > std::numeric_limits<float>::max()) {
                continue;
            }

            const double currentDistance = bestDistances.at(neighbor);
            MapNode *neighborPrimary = neighbor->mapNodeSourceForSharedHydro;
            const bool shorterPath = neighborDistance < currentDistance;
            const bool equalPathWithEarlierPrimary = neighborDistance == currentDistance &&
                neighborPrimary != nullptr &&
                queueEntry.primaryOrder < mapOrder.at(neighborPrimary);
            if (shorterPath || equalPathWithEarlierPrimary) {
                bestDistances[neighbor] = neighborDistance;
                neighbor->hydroNodeDistance = static_cast<float>(neighborDistance);
                neighbor->nearestHydroNode = queueEntry.primaryMapNode->nearestHydroNode;
                neighbor->mapNodeSourceForSharedHydro = queueEntry.primaryMapNode;
                dijkstraQueue.push({neighborDistance, queueEntry.primaryOrder, neighbor, queueEntry.primaryMapNode});
            }
        }
    }
}

void assignNearestHydroNodesByEdgeDistance(
    std::vector<MapNode *> &map,
    const std::vector<MapNode *> &initialNodes
) {

    std::unordered_map<MapNode *, size_t> mapOrder;
    std::unordered_map<MapNode *, double> bestDistances;
    mapOrder.reserve(map.size());
    bestDistances.reserve(map.size());
    for (size_t mapNodeIndex = 0; mapNodeIndex < map.size(); ++mapNodeIndex) {
        mapOrder.emplace(map[mapNodeIndex], mapNodeIndex);
        bestDistances.emplace(map[mapNodeIndex], std::numeric_limits<double>::infinity());
    }
    for (MapNode *primaryNode : initialNodes) {
        bestDistances[primaryNode] = 0.0;
    }

    DijkstraMinQueue dijkstraQueue;
    initializeDijkstraQueue(dijkstraQueue, initialNodes, mapOrder);
    assignRemainingMapNodesToHydroNodes(dijkstraQueue, bestDistances, mapOrder);

    for (MapNode *node : map) {
        if (node->nearestHydroNode == nullptr || !std::isfinite(node->hydroNodeDistance)) {
            throw std::runtime_error("Map node " + std::to_string(node->id) +
                                     " is unreachable from every primary hydro match.");
        }
    }
}

void assignHydroNodesToMapNodes(std::vector<MapNode *> &map, std::vector<DistribHydroNode> &hydroNodes) {
    const std::vector<MapNode *> primaryNodes = makePrimaryHydroMatchAssignments(map, hydroNodes);
    if (!map.empty() && primaryNodes.empty()) {
        std::ostringstream errorMessage;
        errorMessage << "No map node has a primary hydro match within " << nearbyHydroMatchRadiusMeters << " m.";
        throw std::runtime_error(errorMessage.str());
    }
    assignNearestHydroNodesByEdgeDistance(map, primaryNodes);
}

// Split a string into a list of strings delimited by the character given in argument "c"
std::vector<std::string> split(std::string &s, char c) {
    std::vector<std::string> result;
    std::stringstream ss(s);
    std::string line;
    // Get the next block of characters terminated by c, until none are left (getline returns 0 when this is the case)
    while (std::getline(ss, line, c)) {
        // Add the block to the result list
        result.push_back(line);
    }
    return result;
}

// Load a list of integers from a file (where each integer is on its own line)
// The argument "out" is where the results will be stored
void loadIntList(std::string &filePath, std::vector<int> &out) {
    std::ifstream f;
    f.open(filePath);
    std::string line;
    // Get lines from the file until it's empty
    while (std::getline(f, line)) {
        // For each line
        // Make sure the line isn't empty before trying to parse an int
        if (line.size() > 0)
            out.push_back(std::stoi(line));
    }
}

// Alias for loadIntList that creates a new list to store the results
std::vector<int> loadIntList(std::string &filePath) {
    std::vector<int> result;
    loadIntList(filePath, result);
    return result;
}

// Load a list of floats from a file (where each float is on its own line)
// The argument "out" is where the results will be stored
void loadFloatList(std::string &filePath, std::vector<float> &out) {
    std::ifstream f;
    f.open(filePath);
    std::string line;
    // Get lines from the file until it's empty
    while (std::getline(f, line)) {
        // For each line
        // Make sure the line isn't empty before trying to parse a float
        if (line.size() > 0)
            out.push_back(std::stof(line));
    }
}

// Load every nth float from a list of floats
std::vector<float> loadFloatListInterleaved(std::string &filePath, int n) {
    std::vector<float> result;
    std::ifstream f;
    f.open(filePath);
    std::string line;
    int i = 0;
    while (std::getline(f, line)) {
        if (line.size() > 0) {
            if (i % n == 0) {
                result.push_back(std::stof(line));
            }
            ++i;
        }
    }
    return result;
}

// Alias for loadFloatList that creates a new list to store the results in
std::vector<float> loadFloatList(std::string &filePath) {
    std::vector<float> result;
    loadFloatList(filePath, result);
    return result;
}

// Intermediate datatype to hold the node information loaded from a map vertex CSV
typedef struct MapNodeData {
    unsigned id;
    float area;
    float elev;
    float pathDist;
    HabitatType type;
    MapNodeData(unsigned id, float area, float pathDist, float elev, HabitatType type)
     : id(id), area(area), elev(elev), pathDist(pathDist), type(type) {}
} MapNodeData;



void outputNodeCounts(const std::vector<MapNode*> &nodes, const std::string &nodeCategory) {
    std::unordered_map<HabitatType, int> habitatTypeCount;

    // Count nodes by habitat type
    for (const auto* node : nodes) {
        habitatTypeCount[node->habitat.fineType()]++;
    }

    // Output the counts
    for (const auto& [type, count] : habitatTypeCount) {
        if (count > 0) {
            std::cout << nodeCategory << " nodes: " << count << " " << Habitat::toString(type) << std::endl;
        }
    }
}



// Clean up edges that point to deleted or nonexistent nodes
void fixBrokenEdges(std::vector<MapNode *> &map) {
    std::unordered_set<MapNode *> allNodes;
    for (MapNode *node : map) {
        allNodes.insert(node);
    }
    for (MapNode* node : map) {
        auto& edges = node->edges;
        edges.erase(
            std::remove_if(edges.begin(), edges.end(),
                [&](const Edge& edge) {
                    return !allNodes.count(edge.otherEnd(node));
                }),
            edges.end()
        );
    }
}

// checks for "distributaries" that aren't connected to the actual distributary network.
// contains code to change them to blind channels, but
// actually exits if that or various other error conditions are found
void checkDisjointDistributariesAndOtherMapErrors(std::vector<MapNode *> &map, std::vector<MapNode *> &recPoints, std::unordered_set<MapNode *> &protectedNodes) {
    std::unordered_set<MapNode *> connected;
    std::vector<MapNode *> fringe;
    // Do a graph traversal to find which nodes are connected to the distributary network
    // Start from the recruit point
    for (MapNode *node : recPoints) {
        fringe.push_back(node);
    }
    while (fringe.size() != 0) {
        MapNode *curr = fringe.back();
        fringe.pop_back();
        if (!connected.count(curr)) {
            connected.insert(curr);
            for (Edge &e: curr->edges) {
                fringe.push_back(e.otherEnd(curr));
            }
        }
    }
    unsigned corrected = 0;
    unsigned edgeless = 0;
    unsigned orphaned_protected = 0;
    unsigned disconnected_count = 0;
    for (MapNode *node : map) {
        bool disconnected = !connected.count(node);
        if (disconnected) {
            ++disconnected_count;
        }
        if (disconnected && node->edges.empty()) {
            ++edgeless;
            if (protectedNodes.count(node)) {
                ++orphaned_protected;
            }
        }
        if (node->habitat.isDistributary() && disconnected) {
            node->habitat = Habitat(HabitatType::BlindChannel);
            ++corrected;
        }
    }
    std::cout << "Made  " << corrected << " disconnected 'distributary' nodes into blind channels" << std::endl;
    std::cout << "Found " << disconnected_count << " disconnected nodes" << std::endl;
    std::cout << "Found " << edgeless << " orphaned nodes" << std::endl;
    std::cout << "Found " << orphaned_protected << " orphaned protected nodes" << std::endl;

    if (corrected > 0 || disconnected_count > 0 || edgeless > 0 || orphaned_protected > 0) {
        std::cout << "Please correct the above non-zero reports!" << std::endl;
        std::exit(1);
    }
}

void identifyProtectedNodes(const std::vector<MapNode *> &monitoringPoints, const std::unordered_map<MapNode *, SamplingSite *> &samplingSitesByNode, const std::vector<MapNode *> &recPoints, std::unordered_set<MapNode *> &protectedNodes) {
    for (MapNode *node : monitoringPoints) {
        protectedNodes.insert(node);
    }
    for (auto nodePair : samplingSitesByNode) {
        protectedNodes.insert(nodePair.first);
    }
    for (MapNode *node : recPoints) {
        protectedNodes.insert(node);
    }
}

std::unordered_set<MapNode *> identifyDisconnectedNodes(const std::vector<MapNode *> & map, const std::vector<MapNode *> &recruitPoints) {
    std::unordered_set<MapNode *> connectedNodes;
    std::vector<MapNode *> walker;
    // Do a graph traversal to find which nodes are connected to the distributary network
    // Start from the recruit point
    for (MapNode *node : recruitPoints) {
        walker.push_back(node);
    }
    while (!walker.empty()) {
        MapNode *node = walker.back();
        walker.pop_back();
        if (!connectedNodes.count(node)) {
            connectedNodes.insert(node);
            for (const Edge &e : node->edges) {
                walker.push_back(e.otherEnd(node));
            }
        }
    }

    std::unordered_set<MapNode *> disconnectedNodes;
    for (MapNode *node : map) {
        if (connectedNodes.count(node) == 0) {
            disconnectedNodes.insert(node);
        }
    }
    return disconnectedNodes;
}


void removeDisconnectedNodes(const std::unordered_set<MapNode *> &disconnectedNodes, std::vector<MapNode *> &map,
                             std::vector<MapNode *> &recruitPoints, std::vector<MapNode *> &monitoringPoints,
                             std::vector<SamplingSite *> &samplingSites,
                             std::unordered_map<MapNode *, SamplingSite *> &samplingSitesByNode) {
    for (MapNode *disconnectedNode : disconnectedNodes) {
        auto recruitIter = std::find(recruitPoints.begin(), recruitPoints.end(), disconnectedNode);
        if (recruitIter != recruitPoints.end()) {
            recruitPoints.erase(recruitIter);
        }

        auto monitoringPointsIter = std::find(monitoringPoints.begin(), monitoringPoints.end(), disconnectedNode);
        if (monitoringPointsIter != monitoringPoints.end()) {
            monitoringPoints.erase(monitoringPointsIter);
        }

        SamplingSite* samplingSite = nullptr;
        auto samplingNodeMapIter = samplingSitesByNode.find(disconnectedNode);
        if (samplingNodeMapIter != samplingSitesByNode.end()) {
            samplingSite = samplingNodeMapIter->second;
            samplingSitesByNode.erase(samplingNodeMapIter);
        }

        if (samplingSite != nullptr) {
            auto pointsIter = std::find(samplingSite->points.begin(), samplingSite->points.end(), disconnectedNode);
            if (pointsIter != samplingSite->points.end()) {
                samplingSite->points.erase(pointsIter);
            }

            if (samplingSite->points.empty()) {
                auto samplingSitesIter = std::find(samplingSites.begin(), samplingSites.end(), samplingSite);
                if (samplingSitesIter != samplingSites.end()) {
                    samplingSites.erase(samplingSitesIter);
                    delete samplingSite;
                }
            }
        }

        auto mapIter = std::find(map.begin(), map.end(), disconnectedNode);
        if (mapIter != map.end()) {
            std::cout << "Removing disconnected node " << disconnectedNode->id << std::endl;
            map.erase(mapIter);
            delete disconnectedNode;
        }
    }
}

void reportDuplicateEdges(const std::vector<MapNode *> &nodes) {
    int duplicateEdges = 0;
    for (const MapNode *node: nodes) {
        for (size_t i = 0; i < node->edges.size(); i++) {
            for (size_t j = i + 1; j < node->edges.size(); j++) {
                if (node->edges[i].source == node->edges[j].source &&
                    node->edges[i].target == node->edges[j].target) {
                    duplicateEdges++;
                    }
            }
        }
    }
    std::cout << "Found " << duplicateEdges << " duplicate edges" << std::endl;
}

bool hasReversedEdgeOf(const Edge &newEdge) {
    const auto &edges = newEdge.source->edges;
    return std::any_of(edges.begin(), edges.end(),
        [&](const Edge &old_edge) {
            return old_edge.source == newEdge.target
                && old_edge.target == newEdge.source;
        }
    );
}

bool hasMatchingEdge(const std::vector<Edge>& edges, const Edge& e) {
    return std::any_of(edges.begin(), edges.end(),
        [&](const Edge& old_edge) {
            return old_edge.source == e.source && old_edge.target == e.target;
        });
}

void addEdgeIfNotDuplicate(std::vector<Edge>& edges, const Edge& e) {
    if (!hasMatchingEdge(edges, e)) {
        edges.push_back(e);
    }
}

void checkAndAddEdge(Edge e) {
    MapNode* edgeSource = e.source;
    MapNode* edgeTarget = e.target;

    if (edgeSource == edgeTarget)
        return;

    if (hasReversedEdgeOf(e))
        return;

    // populate the unified edge list on both endpoints
    addEdgeIfNotDuplicate(edgeSource->edges, e);
    addEdgeIfNotDuplicate(edgeTarget->edges, e);
}

struct EdgeValidationResult {
    bool passed = true;
    size_t totalNodes = 0;
    size_t totalUniqueEdges = 0;
    std::vector<std::string> errors;

    void fail(const std::string &msg) {
        passed = false;
        errors.push_back(msg);
    }
};

void validateAllEdgeConsistency(const std::vector<MapNode *> &map) {
    EdgeValidationResult result;
    result.totalNodes = map.size();

    std::unordered_set<MapNode *> mapSet(map.begin(), map.end());

    for (MapNode *node : map) {

        if (node->edges.empty() && node->id != -1) {
            result.fail("Node " + std::to_string(node->id) + ": no edges");
        }
        for (size_t i = 0; i < node->edges.size(); i++) {
            const Edge &e = node->edges[i];
            if (e.source != node && e.target != node) {
                result.fail("Node " + std::to_string(node->id)
                    + ": edges[" + std::to_string(i) + "] has neither source nor target == this node");
            }

            if (e.source == e.target) {
                result.fail("Node " + std::to_string(node->id) + ": self-loop in edges");
            }

            MapNode *other = e.otherEnd(node);
            if (mapSet.count(other) == 0) {
                result.fail("Node " + std::to_string(node->id)
                    + ": edges references neighbor not in map");
            }

            for (size_t j = i + 1; j < node->edges.size(); j++) {
                if (node->edges[i].source == node->edges[j].source
                    && node->edges[i].target == node->edges[j].target) {
                    result.fail("Node " + std::to_string(node->id)
                        + ": duplicate edge ("
                        + std::to_string(node->edges[i].source->id) + " -> "
                        + std::to_string(node->edges[i].target->id) + ")");
                }
            }

            bool found = std::any_of(
                other->edges.begin(), other->edges.end(),
                [&e](const Edge &oe) {
                    return oe.source == e.source && oe.target == e.target;
                }
            );
            if (!found) {
                result.fail("Node " + std::to_string(node->id)
                    + ": edge (" + std::to_string(e.source->id) + " -> "
                    + std::to_string(e.target->id)
                    + ") but neighbor " + std::to_string(other->id)
                    + " has no matching entry in edges");
            }

            if (e.length <= 0.0f) {
                result.fail("Node " + std::to_string(node->id)
                    + ": edges has non-positive length " + std::to_string(e.length));
            }
        }
        result.totalUniqueEdges += node->edges.size();
    }

    if (!result.passed) {
        std::cout << "Validation failed with the following errors:" << std::endl;
        for (const auto &error : result.errors) {
            std::cout << "  " << error << std::endl;
        }
        std::cout << "Total nodes: " << result.totalNodes << std::endl;
        std::cout << "Total unique edges: " << result.totalUniqueEdges << std::endl;
        std::exit(1);
    }
    std::cout << "Edge validation passed" << std::endl;
}


void initializeAllRecruitPoints(std::vector<InitialPopulation> &initialPopulations, std::vector<MapNode *> &dest, const std::unordered_map<unsigned int, unsigned int> &csvIdToLocalIndex) {
    for (auto &initialPopulation : initialPopulations) {
        initialPopulation.setRecruitPoints(dest, csvIdToLocalIndex);
    }
}



bool readNodes(std::vector<MapNode *> &dest, std::istream &locationFile) {
    std::string line;
    if (!std::getline(locationFile, line)) {
        std::cerr << "Error: Location file is empty." << std::endl;
        return false;
    }

    dest.push_back(new MapNode(-1, -1.0, -1.0));

    int expectedId = 1;
    while (std::getline(locationFile, line)) {
        if (line.empty()) continue;
        std::vector<std::string> chunks = split(line, ',');
        if (chunks.size() < 3) continue;

        int nodeId = std::stoi(chunks[0]);
        float x = std::stof(chunks[1]);
        float y = std::stof(chunks[2]);

        if (nodeId != expectedId) {
            std::cerr << "Error: Node IDs do not start with 1 and increment sequentially. Expected " << expectedId << " but got " << nodeId << std::endl;
            return false;
        }

        dest.push_back(new MapNode(nodeId, x, y));
        expectedId++;
    }
    return true;
}

bool readGeometry(const std::vector<MapNode *> &dest, std::istream &geometryFile) {
    std::string line;
    if (!std::getline(geometryFile, line)) {
        std::cerr << "Error: Geometry file is empty." << std::endl;
        return false;
    }
    while (std::getline(geometryFile, line)) {
        if (line.empty()) continue;

        std::vector<std::string> chunks = split(line, ',');

        if (chunks.size() < 4) {
            std::cerr << "Error: Bad geometry file line: " << line << std::endl;
            return false;
        }

        int nodeId = std::stoi(chunks[0]);
        float x = std::stof(chunks[1]);
        float y = std::stof(chunks[2]);
        float area = std::stof(chunks[3]);

        if (nodeId < 1 || nodeId > dest.size()-1) {
            std::cerr << "Error: Geometry (area) node ID " << nodeId << " out of range. Expected range 1-" << dest.size
            ()-1
            << std::endl;
            return false;
        }
        if (static_cast<int>(x) != static_cast<int>(dest[nodeId]->x)
            || static_cast<int>(y) != static_cast<int>(dest[nodeId]->y)) {
            std::cerr << "Error: Geometry (area) file x or y coords don't match node file data for node ID " <<
                nodeId << std::endl;
            return false;
        }

        dest[nodeId]->area = area;
    }
    return true;
}

bool hasExactDuplicate(const MapNode* node, int idA, int idB) {
    return std::any_of(node->edges.begin(), node->edges.end(), [&](const Edge& e) {
        return e.source->id == idA && e.target->id == idB;
    });
}

bool hasAnyMatchingEdge(const MapNode* node, int idA, int idB) {
    return std::any_of(node->edges.begin(), node->edges.end(), [&](const Edge& e) {
        return (e.source->id == idA && e.target->id == idB) ||
               (e.source->id == idB && e.target->id == idA);
    });
}

bool readEdges(const std::vector<MapNode *> & dest, std::istream & edgesFile) {
    std::string line;
    if (!std::getline(edgesFile, line)) {
        std::cerr << "Error: Edges file is empty." << std::endl;
        return false;
    }

    while (std::getline(edgesFile, line)) {
        if (line.empty()) continue;
        std::vector<std::string> chunks = split(line, ',');
        if (chunks.size() < 3) {
            std::cerr << "Error: Bad edges file line: " << line << std::endl;
            continue;
        }

        int idA = std::stoi(chunks[0]);
        int idB = std::stoi(chunks[1]);
        float distance = std::stof(chunks[2]);

        if (idA < 1 || idA >= (int)dest.size() || idB < 1 || idB >= (int)dest.size()) {
            std::cerr << "Error: Edge node ID out of range: " << idA << ", " << idB << std::endl;
            continue;
        }

        MapNode* nodeA = dest[idA];
        MapNode* nodeB = dest[idB];

        if (idA == idB) {
            std::cerr << "Error: Self-loop edge discarded for node " << idA << std::endl;
            continue;
        }

        if (hasAnyMatchingEdge(nodeA, idA, idB) || hasAnyMatchingEdge(nodeB, idA, idB)) {
            if (hasExactDuplicate(nodeA, idA, idB) || hasExactDuplicate(nodeB, idA, idB)) {
                std::cerr << "Error: Duplicate edge " << idA << "->" << idB << " discarded." << std::endl;
            } else {
                std::cerr << "Error: Effective duplicate edge " << idA << "->" << idB << " (matches " << idB << "->" << idA << ") discarded." << std::endl;
            }
            continue;
        }

        Edge e(nodeA, nodeB, distance);
        nodeA->edges.push_back(e);
        nodeB->edges.push_back(e);
    }
    return true;
}


bool readNodeHabitatTypes(const std::vector<MapNode *> &dest, std::istream &nodeHabitatFile) {
    std::string line;
    if (!std::getline(nodeHabitatFile, line)) {
        std::cerr << "Error: Node habitats file is empty." << std::endl;
        return false;
    }

    bool success = true;

    while (std::getline(nodeHabitatFile, line)) {
        if (line.empty()) continue;
        std::vector<std::string> chunks = split(line, ',');
        if (chunks.size() < 2) {
            std::cerr << "Error: Bad node habitat file line: " << line << std::endl;
            success = false;
            continue;
        }

        int id = std::stoi(chunks[0]);
        std::string habitatName = chunks[1];

        if (id < 1 || id >= (int)dest.size()) {
            std::cerr << "Error: Node ID out of range in habitat file: " << id << std::endl;
            success = false;
            continue;
        }

        HabitatType habType;
        if (!Habitat::tryParse(habitatName, habType)) {
            std::cerr << "Error: Unknown habitat type: " << habitatName << std::endl;
            success = false;
            continue;
        }

        dest[id]->habitat = Habitat(habType);
    }
    return success;
}


void loadMap(
    std::vector<MapNode *> &dest,
    std::string &locationFilePath,
    std::string &edgeFilePath,
    std::string &geometryFilePath,
    std::string &nodeHabitatsFilePath,
    std::vector<DistribHydroNode> &hydroNodes,
    std::vector<InitialPopulation> &initialPopulations,
    std::vector<MapNode *> &monitoringPoints,
    std::vector<SamplingSite *> &samplingSites,
    float blindChannelSimplificationRadius,
    const ModelConfigMap &configMap
) {
    // return;

    std::ifstream locationFile;
    locationFile.open(locationFilePath);
    bool result = readNodes(dest, locationFile);
    if (!result) {
        std::cerr << "Error: Failed to read nodes from " << locationFilePath << " file." << std::endl;
        exit(1);
    }

    std::ifstream geometryFile;
    geometryFile.open(geometryFilePath);
    result = readGeometry(dest, geometryFile);
    if (!result) {
        std::cerr << "Error: Failed to read areas from " << geometryFilePath << " file." << std::endl;
        exit(1);
    }

    std::ifstream edgeFile;
    edgeFile.open(edgeFilePath);
    result = readEdges(dest, edgeFile);
    if (!result) {
        std::cerr << "Error: Failed to read edges from " << edgeFilePath << " file." << std::endl;
        exit(1);
    }
    validateAllEdgeConsistency(dest);
    reportDuplicateEdges(dest);

    std::ifstream nodeHabitatsFile;
    nodeHabitatsFile.open(nodeHabitatsFilePath);
    result = readNodeHabitatTypes(dest, nodeHabitatsFile);
    if (!result) {
        std::cerr << "Error: Failed to read node habitat types from " << nodeHabitatsFilePath << " file." << std::endl;
        exit(1);
    }

    std::unordered_map<unsigned int, unsigned int> csvIdToLocalIndex;
    initializeAllRecruitPoints(initialPopulations, dest, csvIdToLocalIndex);

    std::vector<MapNode *> recruitPoints;
    for (auto initialPopulation : initialPopulations) {
        recruitPoints.insert(recruitPoints.end(), initialPopulation.recPoints.begin(), initialPopulation.recPoints.end());
    }

    std::unordered_map<MapNode *, SamplingSite *> samplingSitesByNode;
    auto zeroBasedDest = std::vector<MapNode *>(dest.begin() + 1, dest.end());
    std::unordered_set<MapNode *> disconnectedNodes = identifyDisconnectedNodes(zeroBasedDest, recruitPoints);
    if (!disconnectedNodes.empty()) {
        std::cerr << "Error: Found " << disconnectedNodes.size()
                  << " map nodes disconnected from all recruit points." << std::endl;
        exit(1);
    }

    std::unordered_set<MapNode *> protectedNodes;
    checkDisjointDistributariesAndOtherMapErrors(zeroBasedDest, recruitPoints, protectedNodes);

    try {
        assignHydroNodesToMapNodes(zeroBasedDest, hydroNodes);
    } catch (const std::exception &error) {
        std::cerr << "Error: Hydro node assignment failed: " << error.what() << std::endl;
        exit(1);
    }

    outputNodeCounts(zeroBasedDest, "Map");
    std::cout << "Finished loading map" << std::endl;
}
