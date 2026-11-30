#include <catch2/catch_test_macros.hpp>
#include <cmath>
#include <limits>
#include <memory>
#include <stdexcept>
#include <vector>

#include "hydro_node_assigner.h"

namespace {

struct MapNodesOwner {
    std::vector<MapNode *> nodes;

    ~MapNodesOwner() {
        for (MapNode *node : nodes) {
            delete node;
        }
    }
};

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

    HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes);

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

    HydroNodeAssigner::assignHydroNodesToMapNodes(utmMap.nodes, utmHydroNodes);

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

    HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes);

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

    HydroNodeAssigner::assignHydroNodesToMapNodes(boundaryMap.nodes, boundaryHydroNodes);

    REQUIRE(boundaryNode->nearestHydroNode == &boundaryHydroNodes[0]);

    MapNodesOwner outsideMap;
    MapNode *outsideNode = addOwnedMapNode(outsideMap, 1, 0.0f, 0.0f);
    std::vector<DistribHydroNode> outsideHydroNodes;
    addHydroNode(outsideHydroNodes, 42,
                 std::nextafter(100.0f, std::numeric_limits<float>::infinity()));

    REQUIRE_THROWS_AS(HydroNodeAssigner::assignHydroNodesToMapNodes(outsideMap.nodes, outsideHydroNodes), std::runtime_error);
    REQUIRE(outsideNode->nearestHydroNode == nullptr);
}

TEST_CASE("near hydro ties choose the earliest hydro vector entry", "[load][hydro-mapping]") {
    MapNodesOwner map;
    MapNode *mapNode = addOwnedMapNode(map, 1, 0.0f, 0.0f);
    std::vector<DistribHydroNode> hydroNodes;
    addHydroNode(hydroNodes, 900, 2.0f);
    addHydroNode(hydroNodes, 2, -2.0f);

    HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes);

    REQUIRE(mapNode->nearestHydroNode == &hydroNodes[0]);
}

TEST_CASE("near hydro competition chooses the closest map node even when visited later", "[load][hydro-mapping]") {
    MapNodesOwner map;
    MapNode *fartherMapNode = addOwnedMapNode(map, 1, 15.0f, 0.0f);
    MapNode *closerMapNode = addOwnedMapNode(map, 2, 5.0f, 0.0f);
    connectMapNodes(fartherMapNode, closerMapNode, 2.0f);
    std::vector<DistribHydroNode> hydroNodes;
    addHydroNode(hydroNodes, 100, 0.0f);

    HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes);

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

        HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes);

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

        HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes);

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

    HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes);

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

    HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes);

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

        REQUIRE_NOTHROW(HydroNodeAssigner::assignHydroNodesToMapNodes(map, hydroNodes));
        REQUIRE(map.empty());
    }

    SECTION("no viable primary clears previous mapping state") {
        MapNodesOwner map;
        MapNode *node = addOwnedMapNode(map, 1, 0.0f, 0.0f);
        std::vector<DistribHydroNode> hydroNodes;
        addHydroNode(hydroNodes, 1, 0.0f);

        HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes);
        REQUIRE(node->nearestHydroNode == &hydroNodes[0]);
        REQUIRE(node->hydroNodeDistance == 0.0f);

        hydroNodes[0].x = 1000.0f;

        REQUIRE_THROWS_AS(HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes), std::runtime_error);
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

        REQUIRE_THROWS_AS(HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes), std::runtime_error);
        REQUIRE(primary->nearestHydroNode == &hydroNodes[0]);
        REQUIRE(unreachable->nearestHydroNode == nullptr);
    }
}

TEST_CASE("hydro assignment rejects invalid coordinates and edge lengths", "[load][hydro-mapping]") {
    SECTION("map coordinates must be finite") {
        MapNodesOwner map;
        addOwnedMapNode(map, 1, std::numeric_limits<float>::quiet_NaN(), 0.0f);
        std::vector<DistribHydroNode> hydroNodes;

        REQUIRE_THROWS_AS(HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes), std::invalid_argument);
    }

    SECTION("hydro coordinates must be finite") {
        MapNodesOwner map;
        addOwnedMapNode(map, 1, 0.0f, 0.0f);
        std::vector<DistribHydroNode> hydroNodes;
        addHydroNode(hydroNodes, 1, std::numeric_limits<float>::infinity());

        REQUIRE_THROWS_AS(HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes), std::invalid_argument);
    }

    SECTION("edge lengths must be nonnegative") {
        MapNodesOwner map;
        MapNode *first = addOwnedMapNode(map, 1, 0.0f, 0.0f);
        MapNode *second = addOwnedMapNode(map, 2, 1.0f, 0.0f);
        connectMapNodes(first, second, -1.0f);
        std::vector<DistribHydroNode> hydroNodes;
        addHydroNode(hydroNodes, 1, 0.0f);

        REQUIRE_THROWS_AS(HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes), std::invalid_argument);
    }

    SECTION("edge lengths must be finite") {
        MapNodesOwner map;
        MapNode *first = addOwnedMapNode(map, 1, 0.0f, 0.0f);
        MapNode *second = addOwnedMapNode(map, 2, 1.0f, 0.0f);
        connectMapNodes(first, second, std::numeric_limits<float>::infinity());
        std::vector<DistribHydroNode> hydroNodes;
        addHydroNode(hydroNodes, 1, 0.0f);

        REQUIRE_THROWS_AS(HydroNodeAssigner::assignHydroNodesToMapNodes(map.nodes, hydroNodes), std::invalid_argument);
    }
}
