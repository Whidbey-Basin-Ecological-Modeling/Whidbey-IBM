#include "hydro_node_assigner.h"

#include <cmath>
#include <limits>
#include <optional>
#include <queue>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {

constexpr double exactHydroMatchRadiusMeters = 1.0;
constexpr double nearbyHydroMatchRadiusMeters = 100.0;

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

}

void HydroNodeAssigner::assignHydroNodesToMapNodes(
    std::vector<MapNode *> &map,
    std::vector<DistribHydroNode> &hydroNodes
) {
    const std::vector<MapNode *> primaryNodes = makePrimaryHydroMatchAssignments(map, hydroNodes);
    if (!map.empty() && primaryNodes.empty()) {
        std::ostringstream errorMessage;
        errorMessage << "No map node has a primary hydro match within " << nearbyHydroMatchRadiusMeters << " m.";
        throw std::runtime_error(errorMessage.str());
    }
    assignNearestHydroNodesByEdgeDistance(map, primaryNodes);
}