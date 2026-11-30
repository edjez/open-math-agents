// The unmarked minimum-degree-three search shares the marked path engine.
#define ERDOS64_DEGREE_PATHS_NO_MAIN
#include "verify_marked_paths.cpp"

int main(int argc, char** argv) { return degree_paths_main(argc, argv, false); }
