# A native certificate for the seven-dimensional snake

The maximum length of an induced path in the seven-dimensional cube is **50 edges**. Kochut established this value in 1996. This computation reproduces the upper bound by a different pruning rule. The labelled path in [lower50.json](lower50.json) realizes it. Vertices are integers from 0 to 127. Adjacency means that their binary representations differ in one bit.

Translate the initial vertex to zero and use coordinates in their order of first appearance. When extending an induced path, the closed neighborhoods of all vertices strictly before its endpoint are forbidden. The next vertex is a neighbor of the endpoint outside this mask. All later vertices avoid the current endpoint’s closed neighborhood as well. These rules preserve every induced path up to cube automorphisms.

Partition the cube into eight four-dimensional faces. The part of a simple induced path contained in any face induces a linear forest, a graph without cycles and with maximum degree two. For each of the 65,536 possible free-vertex masks in a face, dynamic programming calculates the maximum number of vertices in such a forest. A mask that is already a linear forest contributes its size. For any other mask, maximize over deletion of one vertex. Summing the eight table entries bounds the number of remaining path vertices. The search checks three coordinate partitions. For each candidate next vertex, it also restricts to the reachable component and checks parity counts, since the subsequent vertices alternate colors.

The search targeted length 51. It covered 130,535 normalized prefixes at depth 13 in 4,080 disjoint intervals. Counting the common prefix tree once gives 2,807,551,105 visited states. The audit checked every interval and repeated five intervals with a separate local build. A six-dimensional control found the unique normalized 26-edge path and ruled out 27. Turning off the stronger pruning reproduced its positive result. The full seven-dimensional computation ran natively. Lean verification is tracked separately.

The companion program [pairs.cpp](pairs.cpp) enumerates all 651,077 normalized six-dimensional path prefixes. It shows that two paths starting together and otherwise disjoint can have 49 edges in total, and rules out totals of 50, 51 and 52. Placing the paths on opposite sides of a cube coordinate and connecting their start vertices gives a 50-edge snake crossing that coordinate exactly once.

From this directory, compile the verifier and audit the archived computation.

```sh
c++ -std=c++17 -O3 search.cpp -o search
python3 audit.py full.tar.gz
```

Archive SHA-256 is `28b2ed39399bfd6550217c6a07f26ba26da9dab78eaf90ad7db409926f1f7599`.
