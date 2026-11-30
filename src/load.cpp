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

        const std::optional<HydroNodeCandidate> candidate = findClosestHydroNodeWithinRadius(
            *mapNode,
            hydroNodes,
            nearbyHydroMatchRadiusMeters,
            &hydroNodesUsedByExactMatches
        );
        if (candidate) {
            std::optional<MapNodeCandidate> &winningMapNode = winningMapNodes[candidate->hydroNodeIndex];
            if (!winningMapNode || candidate->distanceMeters < winningMapNode->distanceMeters) {
                winningMapNode = MapNodeCandidate{mapNode, candidate->distanceMeters};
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

// Adjust the map's elevation values to make the minimum depth in distributary channels
// at least a cutoff value (20cm)
// void fixElevations(std::vector<MapNode *> &map, std::vector<DistribHydroNode> &hydroNodes) {
//     const float cutoffDepth = 0.2f;
//     float minDistribDepth = cutoffDepth;
//     for (MapNode *node : map) {
//         if (isDistributary(node->type)) {
//             for (float wse : node->nearestHydroNode->wses) {
//                 float depth = wse - node->elev;
//                 if (depth < minDistribDepth) {
//                     minDistribDepth = depth;
//                 }
//             }
//         }
//     }
//     float correction = cutoffDepth - minDistribDepth;
//     float minElev = 100.0;
//     std::cout << "Reducing all node elevations by: " << correction << std::endl;
//     for (MapNode *node : map) {
//         node->elev -= correction;
//         if (node->elev < minElev) {
//             minElev = node->elev;
//         }
//     }
//     std::cout << "New minimum elevation: " << minElev << std::endl;
// }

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

// Load sampling site structs from a sampling site CSV
// In order to do this, we have to figure out what the closest map nodes
// to link to the site are, since sites are defined by coordinates that likely aren't overlapping a node
/*
void loadSamplingSites(std::string &filePath, std::vector<MapNode *> &map, std::vector<SamplingSite> &out) {
    std::ifstream file;
    file.open(filePath);
    std::string line;
    bool first = true;
    size_t id = 0;
    while (std::getline(file, line)) {
        if (first) {
            // Skip the first line since it's a header with field names
            first = false;
            continue;
        }
        std::vector<std::string> chunks = split(line, ',');
        // Parse the coordinates from the CSV row
        float siteX = std::stof(chunks[0]);
        float siteY = std::stof(chunks[1]);
        // Create the sampling site struct from the position, name and ID fields in the CSV row
        out.emplace_back(siteX, siteY, chunks[2], id);
        ++id;
        // Get a reference to it
        SamplingSite &site = out.back();
        // Find all nodes within 20 meters of the site (and find the closest node while we're at it)
        MapNode *closest = map[0];
        float minDistance = distance(closest->x, closest->y, siteX, siteY);
        for (MapNode *node : map) {
            float currDistance = distance(node->x, node->y, siteX, siteY);
            if (currDistance < minDistance) {
                closest = node;
                minDistance = currDistance;
            }
        }
        site.points.push_back(closest);
        std::unordered_set<MapNode *> visited;
        std::vector<MapNode *> fringe;
        fringe.push_back(closest);
        while (fringe.size() > 0) {
            MapNode *curr = fringe.back();
            fringe.pop_back();
            if (!visited.count(curr)) {
                visited.insert(curr);
                site.points.push_back(curr);
                for (Edge &e : curr->edgesOut) {
                    if (!isDistributary(e.target->type) && e.target->type != HabitatType::Nearshore && e.target->pathDist > curr->pathDist) {
                        fringe.push_back(e.target);
                    }
                }
                for (Edge &e : curr->edgesIn) {
                    if (!isDistributary(e.source->type) && e.source->type != HabitatType::Nearshore && e.source->pathDist > curr->pathDist) {
                        fringe.push_back(e.source);
                    }
                }
            }
        }
    }
}
*/

// Remove an edge connecting a given node to a given neighbor
// from that node's edge list
// void removeAllEdgesBetween(MapNode *node, MapNode *neighbor) {
//     auto& edges = node->edges;
//     edges.erase(
//         std::remove_if(edges.begin(), edges.end(),
//             [&](const Edge& edge) {
//                 return (edge.source == neighbor || edge.target == neighbor);
//             }),
//         edges.end()
//     );
// }

// Combine two nodes
// MapNode *mergeNodes(MapNode *a, MapNode *b) {
//     MapNode *newNode = new MapNode(
//         a->type,
//         a->area + b->area,
//         (a->elev + b->elev) * 0.5f,
//         (a->pathDist + b->pathDist) * 0.5f
//     );
//     newNode->id = a->id;
//
//     newNode->x = (a->x + b->x) / 2.0f;
//     newNode->y = (a->y + b->y) / 2.0f;
//
//     float extraLength = sqrt((a->x - b->x) * (a->x - b->x) + (a->y - b->y) * (a->y - b->y)) * 0.5f;
//
//     auto hasEdgeExact = [](const std::vector<Edge> &edges, MapNode *src, MapNode *dst) {
//         return std::any_of(edges.begin(), edges.end(), [&](const Edge &e) {
//             return e.source == src && e.target == dst;
//         });
//     };
//
//     auto addDirectedEdgeAllLists = [&](MapNode *src, MapNode *dst, float len) {
//         // Maintain unified edge lists (union of in+out) on both endpoints
//         if (!hasEdgeExact(src->edges, src, dst)) {
//             src->edges.emplace_back(src, dst, len);
//         }
//         if (!hasEdgeExact(dst->edges, src, dst)) {
//             dst->edges.emplace_back(src, dst, len);
//         }
//     };
//
//     auto rewireEndpoint = [&](MapNode *oldNode, MapNode *otherOldNode) {
//         for (const Edge &e: oldNode->edges) {
//             MapNode *neighbor = e.otherEnd(oldNode);
//
//             // Skip the edge between the two nodes being merged
//             if (neighbor == otherOldNode) {
//                 continue;
//             }
//
//             // Remove any existing edges held by the neighbor that pointed to the old node
//             removeAllEdgesBetween(neighbor, oldNode);
//
//             // Preserve the original direction of the edge relative to oldNode
//             float newLen = e.length + extraLength;
//             if (e.source == oldNode) {
//                 // oldNode -> neighbor becomes newNode -> neighbor
//                 addDirectedEdgeAllLists(newNode, neighbor, newLen);
//             } else {
//                 // neighbor -> oldNode becomes neighbor -> newNode
//                 addDirectedEdgeAllLists(neighbor, newNode, newLen);
//             }
//         }
//     };
//
//     // Create updated edges and remove existing edges held by other nodes that pointed to the old nodes
//     rewireEndpoint(a, b);
//     rewireEndpoint(b, a);
//
//     return newNode;
// }

// Merge nodes that are within a certain radius of each other
// void simplifyBlindChannels(std::vector<MapNode *> &map, float radius,
//                            const std::unordered_set<MapNode *> &protectedNodes) {
//     std::unordered_set<MapNode *> toRemove;
//     std::unordered_set<MapNode *> toAdd;
//
//     for (MapNode *node: map) {
//         // Avoid checking for merges with nodes that will already be merged
//         // Only merge blind channel nodes
//         // Don't touch sampling sites
//         if (toRemove.count(node)
//             || node->type != HabitatType::BlindChannel
//             || protectedNodes.count(node)) {
//             continue;
//         }
//
//         // Unified edges: just iterate neighbors via Edge::otherEnd(node)
//         for (const Edge &e: node->edges) {
//             MapNode *neighbor = e.otherEnd(node);
//
//             // Don't merge nodes that are already involved in merges or protected nodes
//             if (toAdd.count(neighbor) || protectedNodes.count(neighbor)) {
//                 continue;
//             }
//
//             if (neighbor->type == HabitatType::BlindChannel && e.length <= radius) {
//                 // Tests passed, merge current node with its neighbor
//                 toAdd.insert(mergeNodes(node, neighbor));
//                 toRemove.insert(node);
//                 toRemove.insert(neighbor);
//                 break;
//             }
//         }
//     }
//
//     // Condense map list to remove old nodes
//     // targetIt tracks where in the list to write "good" nodes to (nodes that are still in use)
//     auto targetIt = map.begin();
//     // sourceIt tracks where in the list we're examining
//     for (auto sourceIt = map.begin(); sourceIt != map.end(); ++sourceIt) {
//         // Check if the node we're looking at in the list is still good
//         if (toRemove.count(*sourceIt)) {
//             // It should be deleted
//             // Free its memory and wipe it from the list
//             delete *sourceIt;
//             *sourceIt = nullptr;
//         } else {
//             // It should be kept
//             // Shift it over into the target position and update the target position
//             *targetIt = *sourceIt;
//             ++targetIt;
//         }
//     }
//     // Chop off the unused space at the end of the list
//     if (targetIt != map.end()) {
//         map.erase(targetIt, map.end());
//     }
//     // Add the new nodes to the list
//     for (MapNode *newNode: toAdd) {
//         map.push_back(newNode);
//     }
// }

// void simplifyBlindChannels(std::vector<MapNode *> &map, float radius, const std::unordered_set<MapNode *> &protectedNodes) {
//     std::unordered_set<MapNode *> toRemove;
//     std::unordered_set<MapNode *> toAdd;
//     for (MapNode *node : map) {
//         // Avoid checking for merges with nodes that will already be merged
//         // Only merge blind channel nodes
//         // Don't touch sampling sites
//         if (toRemove.count(node)
//             || node->type != HabitatType::BlindChannel
//             || protectedNodes.count(node)) {
//             continue;
//         }
//         // Check outbound edges
//         bool merged = false;
//         for (Edge e : node->edgesOut) {
//             // Don't merge nodes that are already involved in merges or protected nodes
//             if (toAdd.count(e.target) || protectedNodes.count(e.target)) {
//                 continue;
//             }
//             if (e.target->type == HabitatType::BlindChannel && e.length <= radius) {
//                 // Tests passed, merge current node with current edge's endpoint
//                 toAdd.insert(mergeNodes(node, e.target));
//                 toRemove.insert(node);
//                 toRemove.insert(e.target);
//                 merged = true;
//                 // Stop checking
//                 break;
//             }
//         }
//         // Don't bother to check inbound edges if a merge has already been carried out
//         if (merged) {
//             continue;
//         }
//         // Check inbound edges
//         for (Edge e : node->edgesIn) {
//             // Don't merge nodes that are already involved in merges or protected nodes
//             if (toAdd.count(e.source) || protectedNodes.count(e.source)) {
//                 continue;
//             }
//             if (e.source->type == HabitatType::BlindChannel && e.length <= radius) {
//                 // Tests passed, merge current node with current edge's endpoint
//                 toAdd.insert(mergeNodes(node, e.source));
//                 toRemove.insert(node);
//                 toRemove.insert(e.source);
//                 merged = true;
//                 // Stop checking
//                 break;
//             }
//         }
//     }
//     // Condense map list to remove old nodes
//     // targetIt tracks where in the list to write "good" nodes to (nodes that are still in use)
//     auto targetIt = map.begin();
//     // sourceIt tracks where in the list we're examining
//     for (auto sourceIt = map.begin(); sourceIt != map.end(); ++sourceIt) {
//         // Check if the node we're looking at in the list is still good
//         if (toRemove.count(*sourceIt)) {
//             // It should be deleted
//             // Free its memory and wipe it from the list
//             delete *sourceIt;
//             *sourceIt = nullptr;
//         } else {
//             // It should be kept
//             // Shift it over into the target position and update the target position
//             *targetIt = *sourceIt;
//             ++targetIt;
//         }
//     }
//     // Chop off the unused space at the end of the list
//     if (targetIt != map.end()) {
//         map.erase(targetIt, map.end());
//     }
//     // Add the new nodes to the list
//     for (MapNode *newNode : toAdd) {
//         map.push_back(newNode);
//     }
// }

// Create a new node at the halfway point of an edge and link it to the edge's endpoints
// MapNode *elaborateEdge(Edge e) {
//     removeAllEdgesBetween(e.source, e.target);
//     removeAllEdgesBetween(e.target, e.source);
//     float areaFromSource = e.source->area * 0.25f;
//     float areaFromTarget = e.target->area * 0.25f;
//     float newArea = areaFromSource + areaFromTarget;
//     e.source->area -= areaFromSource;
//     e.target->area -= areaFromTarget;
//     MapNode *newNode = new MapNode(e.target->type, newArea, (e.source->elev + e.target->elev)*0.5f, (e.source->pathDist + e.target->pathDist)*0.5f);
//     newNode->x = (e.source->x + e.target->x) * 0.5f;
//     newNode->y = (e.source->y + e.target->y) * 0.5f;
//
//     e.source->edges.emplace_back(e.source, newNode, e.length/2.0f);
//     newNode->edges.emplace_back(e.source, newNode, e.length/2.0f);
//     e.target->edges.emplace_back(newNode, e.target, e.length/2.0f);
//     newNode->edges.emplace_back(newNode, e.target, e.length/2.0f);
//
//     return newNode;
// }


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

// Elaborate all nearshore edges
// void expandNearshoreLinks(std::vector<MapNode *> &map) {
//     std::unordered_set<MapNode *> toAdd;
//
//     for (MapNode *node : map) {
//         bool updated = true;
//         while (updated) {
//             updated = false;
//             for (Edge &e : node->edges) {
//                 if (node == e.target) continue;
//
//                 if (((e.target->type == HabitatType::Nearshore) != (node->type == HabitatType::Nearshore)) && !toAdd.count(e.target)) {
//                     auto newNode = elaborateEdge(e);
//                     toAdd.insert(newNode);
//                     updated = true;
//                     break;
//                 }
//             }
//         }
//     }
//
//     int smallestExistingID = std::numeric_limits<int>::max();
//     for (MapNode *node : map) {
//         if (node->id < smallestExistingID) {
//             smallestExistingID = node->id;
//         }
//     }
//     int newID = std::min(-1, smallestExistingID - 1);
//
//     for (MapNode *newNode : toAdd) {
//         newNode->id = newID;
//         map.push_back(newNode);
//         --newID;
//     }
//
//     outputNodeCounts(std::vector<MapNode*>(toAdd.begin(), toAdd.end()), "Nearshore connector");
//     std::cout << "Created " << toAdd.size() << " new nearshore connector nodes" << std::endl;
// }

// Count all neighbors of a given node that are distributary nodes
// unsigned countAdjacentDistributaryNodes(MapNode &node) {
//     unsigned count = 0;
//     for (Edge &e : node.edgesIn) {
//         if (isDistributary(e.source->type)) {
//             ++count;
//         }
//     }
//     for (Edge &e : node.edgesOut) {
//         if (isDistributary(e.target->type)) {
//             ++count;
//         }
//     }
//     return count;
// }

// Shorthand for the difference in path distance between two nodes
// inline float deltaPathDist(MapNode &node1, MapNode &node2) {
//     return fabs(node1.pathDist - node2.pathDist);
// }


// Figures out which nodes are channel edges and makes sure that every node in a channel
// knows which other nodes are in its "slice" of the channel
// OBSOLETED by new flow data
/*
// Early declaration for a helper method used in assignCrossChannelEdgesFromChannelCenter
void assignCrossChannelEdgesFromNode(MapNode &node);
void assignCrossChannelEdgesFromChannelCenter(MapNode &centerNode) {
    float minDeltaPathDist = 0.0f;
    Edge *bestCandidate = nullptr;
    float minDeltaPathDist2 = 0.0f;
    Edge *bestCandidate2 = nullptr;
    for (Edge &e : centerNode.edgesIn) {
        if (!isDistributary(e.source->type))
            continue;
        float currDeltaPathDist = deltaPathDist(centerNode, *e.source);
        if (currDeltaPathDist < minDeltaPathDist || bestCandidate == nullptr) {
            if (minDeltaPathDist < minDeltaPathDist2 || bestCandidate2 == nullptr) {
                bestCandidate2 = bestCandidate;
                minDeltaPathDist2 = minDeltaPathDist;
            }
            bestCandidate = &e;
            minDeltaPathDist = currDeltaPathDist;
        } else if (currDeltaPathDist < minDeltaPathDist2 || bestCandidate2 == nullptr) {
            bestCandidate2 = &e;
            minDeltaPathDist2 = currDeltaPathDist;
        }
    }
    for (Edge &e : centerNode.edgesOut) {
        if (!isDistributary(e.target->type))
            continue;
        float currDeltaPathDist = deltaPathDist(centerNode, *e.target);
        if (currDeltaPathDist < minDeltaPathDist || bestCandidate == nullptr) {
            if (minDeltaPathDist < minDeltaPathDist2 || bestCandidate2 == nullptr) {
                bestCandidate2 = bestCandidate;
                minDeltaPathDist2 = minDeltaPathDist;
            }
            bestCandidate = &e;
            minDeltaPathDist = currDeltaPathDist;
        } else if (currDeltaPathDist < minDeltaPathDist2 || bestCandidate2 == nullptr) {
            bestCandidate2 = &e;
            minDeltaPathDist2 = currDeltaPathDist;
        }
    }
    centerNode.crossChannelA = bestCandidate;
    centerNode.crossChannelB = bestCandidate2;
}

void assignCrossChannelEdgesFromChannelEdge(MapNode &edgeNode) {
    float minDeltaPathDist = 0.0f;
    Edge *bestCandidate = nullptr;
    MapNode *bestCandidateNeighbor = nullptr;
    for (Edge &e : edgeNode.edgesIn) {
        if (!isDistributary(e.source->type))
            continue;
        float currDeltaPathDist = deltaPathDist(edgeNode, *e.source);
        if (currDeltaPathDist < minDeltaPathDist || bestCandidate == nullptr) {
            bestCandidate = &e;
            bestCandidateNeighbor = e.source;
            minDeltaPathDist = currDeltaPathDist;
        }
    }
    for (Edge &e : edgeNode.edgesOut) {
        if (!isDistributary(e.target->type))
            continue;
        float currDeltaPathDist = deltaPathDist(edgeNode, *e.target);
        if (currDeltaPathDist < minDeltaPathDist || bestCandidate == nullptr) {
            bestCandidate = &e;
            bestCandidateNeighbor = e.target;
            minDeltaPathDist = currDeltaPathDist;
        }
    }
    if (bestCandidate != nullptr) {
        edgeNode.crossChannelA = bestCandidate;
        if (bestCandidateNeighbor->crossChannelA == nullptr) {
            assignCrossChannelEdgesFromNode(*bestCandidateNeighbor);
        }
        if (bestCandidateNeighbor->crossChannelA != nullptr) {
            edgeNode.crossChannelA = bestCandidateNeighbor->crossChannelA;
            if (bestCandidateNeighbor->crossChannelB != nullptr) {
                edgeNode.crossChannelB = bestCandidateNeighbor->crossChannelA;
            }
        }
    }
}

void assignCrossChannelEdgesFromNode(MapNode &node) {
    if (node.type == HabitatType::DistributaryEdge) {
        assignCrossChannelEdgesFromChannelEdge(node);
    } else {
        assignCrossChannelEdgesFromChannelCenter(node);
    }
}

void assignCrossChannelEdges(std::vector<MapNode *> &map) {
    for (MapNode *node : map) {
        if (isDistributary(node->type) && countAdjacentDistributaryNodes(*node) > 2 && node->crossChannelA == nullptr) {
            assignCrossChannelEdgesFromNode(*node);
        }
    }
}
*/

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

// Load a map from vertex, edge, and geometry files
// (additionally runs cleanup on the resulting map graph)
// void loadMap(
//     std::vector<MapNode *> &dest,
//     std::string& locationFilePath,
//     std::string& edgeFilePath,
//     std::string& geometryFilePath,
//     std::string& nodeHabitatsFilePath,
//     std::vector<DistribHydroNode> &hydroNodes,
//     std::vector<InitialPopulation> &initialPopulations,
//     std::vector<MapNode *> &monitoringPoints,
//     std::vector<SamplingSite *> &samplingSites,
//     float blindChannelSimplificationRadius,
//     const ModelConfigMap& configMap
// ) {
//     loadMap2(dest, locationFilePath, edgeFilePath, geometryFilePath, nodeHabitatsFilePath, hydroNodes, initialPopulations, monitoringPoints, samplingSites, blindChannelSimplificationRadius, configMap);

/*    std::ifstream locationFile;
    locationFile.open(locationFilePath);
    std::ifstream edgeFile;
    edgeFile.open(edgeFilePath);
    std::ifstream geometryFile;
    geometryFile.open(geometryFilePath);
    std::string line;
    bool first = true;
    std::unordered_map<std::string, SamplingSite *> samplingSitesByName;
    std::unordered_map<MapNode *, SamplingSite *> samplingSitesByNode;
    std::unordered_map<unsigned int, unsigned int> csvIdToLocalIndex;
    dest.clear();
    // Load node data rom the vertex file
    while (std::getline(locationFile, line)) {
        if (first) {
            // Skip the first line, it's a field name header
            first = false;
            continue;
        }
        std::vector<std::string> chunks = split(line, ',');
        // create a MapNodeData struct to temporarily hold the relevant data until we know
        // an ID to make an actual MapNode with
        // Check the MapNodeData definition for field names
        int csvId = std::stoi(chunks[0]);
        unsigned int nextLocalIndex = dest.size();
        if (csvIdToLocalIndex.count(csvId)) {
            std::cerr << "Multiple nodes with ID " << csvId << "!" << std::endl;
            continue;
        }
        csvIdToLocalIndex[csvId] = nextLocalIndex;
        float area = std::stof(chunks[5]);
        float sourceDistance = std::stof(chunks[7]);
        float elev = std::stof(chunks[10]);
        HabitatType habType = std::stoi(chunks[11]) == 1 ? HabitatType::DistributaryEdge : Habitat::fromString(chunks[6]);

        dest.push_back(new MapNode(
            habType, area, elev, sourceDistance
        ));
        MapNode *node = dest.back();
        node->id = csvId;

        if (std::stoi(chunks[12]) == 1) {
            monitoringPoints.push_back(node);
        }
        std::string siteName = chunks[16];
        if (siteName.length() > 0 && siteName[siteName.length()-1] == '\r') {
            siteName = siteName.substr(0, siteName.length() - 1);
        }

        if (siteName.length() > 0) {
            SamplingSite *site = nullptr;
            if (samplingSitesByName.count(siteName)) {
                site = samplingSitesByName[siteName];
            } else {
                samplingSites.push_back(new SamplingSite(siteName, samplingSites.size()));
                site = samplingSites.back();
                samplingSitesByName[siteName] = site;
            }
            site->points.push_back(node);
            samplingSitesByNode[node] = site;
        }
    }
    // Load edges from the edge file
    first = true;
    while (std::getline(edgeFile, line)) {
        if (first) {
            // Skip the first line, it's a field name header
            first = false;
            continue;
        }
        std::vector<std::string> chunks = split(line, ',');
        if (chunks[14].length() == 0) {
            std::cerr << "Edge " << chunks[1] << " missing source node!" << std::endl;
            continue;
        }
        if (chunks[15].length() == 0) {
            std::cerr << "Edge " << chunks[1] << " missing target node!" << std::endl;
            continue;
        }
        unsigned idSource = std::stoi(chunks[14]);
        unsigned idTarget = std::stoi(chunks[15]);
        if (!(csvIdToLocalIndex.count(idSource) && csvIdToLocalIndex.count(idTarget))) {
            std::cerr << "Edge " << chunks[1] << " has nonexistent source/target!" << std::endl;
            continue;
        }
        float length = std::stof(chunks[18]);

        Edge e(dest[csvIdToLocalIndex[idSource]], dest[csvIdToLocalIndex[idTarget]], length);
        checkAndAddEdge(e);
    }
    // Load node locations from the geometry file
    first = true;
    while (std::getline(geometryFile, line)) {
        if (first) {
            first = false;
            continue;
        }
        std::vector<std::string> chunks = split(line, ',');
        unsigned id = std::stoi(chunks[2]);
        if (!csvIdToLocalIndex.count(id)) {
            std::cerr << "Geometry file references nonexistent node " << id << std::endl;
            continue;
        }
        dest[csvIdToLocalIndex[id]]->x = std::stof(chunks[0]);
        dest[csvIdToLocalIndex[id]]->y = std::stof(chunks[1]);
    }
    initializeAllRecruitPoints(initialPopulations, dest, csvIdToLocalIndex);

    // Clean up clean up everybody do your share
    //condenseMissingNodes(dest);
    reportDuplicateEdges(dest);

    std::vector<MapNode *> recruitPoints;
    for (auto initialPopulation : initialPopulations) {
        recruitPoints.insert(recruitPoints.end(), initialPopulation.recPoints.begin(), initialPopulation.recPoints.end());
    }
    std::unordered_set<MapNode *> disconnectedNodes = identifyDisconnectedNodes(dest, recruitPoints);
    removeDisconnectedNodes(disconnectedNodes, dest, recruitPoints, monitoringPoints, samplingSites, samplingSitesByNode);

    std::unordered_set<MapNode *> protectedNodes;
    identifyProtectedNodes(monitoringPoints, samplingSitesByNode, recruitPoints, protectedNodes);

    simplifyBlindChannels(dest, blindChannelSimplificationRadius, protectedNodes);
    //fixBrokenEdges(dest);
    if (configMap.getInt(ModelParamKey::VirtualNodes)) {
        expandNearshoreLinks(dest);
    };

    //assignCrossChannelEdges(dest); // OBSOLETE
    checkDisjointDistributariesAndOtherMapErrors(dest, recruitPoints, protectedNodes);
    assignHydroNodesToMapNodes(dest, hydroNodes);
    // fixElevations(dest, hydroNodes);

    validateAllEdgeConsistency(dest);
    outputNodeCounts(dest, "Map");
*/
// }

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
