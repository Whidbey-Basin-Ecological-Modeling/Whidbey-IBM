cmake_minimum_required(VERSION 3.16)

set(CMAKE_INCLUDE_CURRENT_DIR ON)

set(MODEL_SOURCES
        ../src/model_config_map.cpp
        ../src/env_sim.cpp
        ../src/fish.cpp
        ../src/fish_movement.cpp
        ../src/fish_movement_downstream.cpp
        ../src/fish_movement_factory.cpp
        ../src/fish_movement_high_awareness.cpp
        ../src/fish_post_movement.cpp
        ../src/habitat.cpp
        ../src/hydro.cpp
        ../src/hydro_node_assigner.cpp
        ../src/initial_population.cpp
        ../src/load.cpp
        ../src/load_utils.cpp
        ../src/map.cpp
        ../src/map_gen.cpp
        ../src/model.cpp
        ../src/predation.cpp
        ../src/salinity_response.cpp
        ../src/util.cpp
)

set(TEST_SOURCES
        fish_mortality_test.cpp
        habitat_test.cpp
        predation_test.cpp
        fish_movement_test.cpp
        hydro_model_test.cpp
        load_utils_test.cpp
        util_test.cpp
        is_missing_indicator_test.cpp
        load_test.cpp
        hydro_node_assigner_test.cpp
        fish_movement_pathfinding_test.cpp
        fish_movement_factory_test.cpp
        fish_move_test.cpp
        fish_movement_high_awareness_test.cpp
        edge_consistency_test.cpp
        fish_post_movement_test.cpp
        model_recruitment_test.cpp
        model_test.cpp
        salinity_response_test.cpp
)

# These tests can use the Catch2-provided main
add_executable(tests
        ${TEST_SOURCES}
        ${MODEL_SOURCES}
)

set_target_properties(tests PROPERTIES
        RUNTIME_OUTPUT_DIRECTORY ${CMAKE_SOURCE_DIR}/bin/${CMAKE_BUILD_TYPE}
)

target_link_libraries(tests PRIVATE
        ${CMAKE_SOURCE_DIR}/local/netcdf-cxx4/lib/libnetcdf_c++4.${DL_EXT}
        ${CMAKE_SOURCE_DIR}/local/netcdf-c/lib/libnetcdf.${DL_EXT}
        pthread
        Catch2::Catch2WithMain)


# These tests need their own main
#add_executable(custom-main-tests test.cpp test-main.cpp)
#target_link_libraries(custom-main-tests PRIVATE Catch2::Catch2)