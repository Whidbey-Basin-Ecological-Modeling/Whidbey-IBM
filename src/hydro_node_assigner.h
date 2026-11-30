#ifndef HYDRO_NODE_ASSIGNER_H
#define HYDRO_NODE_ASSIGNER_H

#include <vector>

#include "map.h"

class HydroNodeAssigner {
public:
    static void assignHydroNodesToMapNodes(std::vector<MapNode *> &map, std::vector<DistribHydroNode> &hydroNodes);
};

#endif // HYDRO_NODE_ASSIGNER_H