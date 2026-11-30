# Minimum-degree-three census through 42 vertices

Every nonempty finite simple graph on at most 42 vertices with minimum degree at least three contains a cycle of length 4, 8, 16 or 32.

The runs cover longest path orders 1 through 42. The baseline executable completed path order 42. The faster executable completed orders 1 through 41 in a separate invocation and exited with native status zero. The [per-order table](cases.tsv) identifies the executable used for each completed case. The [path-42 log](path42.log), [lower path orders log](paths01-41.log), [totals and digests](results.json), and [source checksums](source-sha256.txt) preserve the records.

## Why the search is exhaustive

Assume a counterexample of minimum order, then choose one with the fewest edges. Start from a longest simple path and label it consecutively. Every endpoint of any path spanning those labels has all its neighbors among the labels, since an outside neighbor could extend the path. At a deficient certified endpoint, enumerate every selection of enough new neighbors to reach degree three.

A proposed edge is rejected only when it would close a witnessed forbidden cycle or contradict the minimal choice of counterexample. The cycle checks use simple paths of lengths 3, 7 and 15 for one added edge and lengths 2, 6 and 14 for a pair sharing an endpoint. They also use witnessed paths of lengths 31 and 30 for cycles of length 32. Edge minimality excludes an edge between two vertices of degree at least four. Order minimality excludes a cubic vertex all of whose neighbors have degree at least four, since deleting that vertex preserves minimum degree three. The search uses these rules when the recorded edges certify the required degrees.

A previously closed pair of chords can be reused when a known spanning path relabels the current graph into that case. If the search has no deficient certified endpoint, it branches at any deficient vertex, allowing new labels up to the ambient cap. Any exhibited longer path closes the branch. If a surviving state reaches minimum degree three, the program reports it as unresolved. A missed cycle or relabeling can leave more branches to check.

The faster variant precomputes the interval arithmetic for the 32-cycle witnesses, stores rotations and single-edge choices without allocating their own vectors, and uses the exhibited rotations for relabeling. The replay command disables the additional Hamiltonian-path search. These changes affect search cost and reuse.

## Replay

Run these commands from the directory containing this file.

```sh
shasum -a 256 -c source-sha256.txt
clang++ -std=c++17 -O3 -Wall -Wextra -Wpedantic verify_min_degree_paths.cpp -o /tmp/erdos64-42-baseline
/tmp/erdos64-42-baseline --also-32 --ambient 42 42
```

```sh
mkdir -p /tmp/erdos64-42-fast-source
cp verify_marked_paths.cpp verify_min_degree_paths.cpp /tmp/erdos64-42-fast-source/
patch /tmp/erdos64-42-fast-source/verify_marked_paths.cpp < fast-engine.patch
clang++ -std=c++17 -O3 -Wall -Wextra -Wpedantic /tmp/erdos64-42-fast-source/verify_min_degree_paths.cpp -o /tmp/erdos64-42-fast
env ERDOS64_TEST_REBASE_FUEL=0 /tmp/erdos64-42-fast --also-32 --ambient 42 41 40 39 38 37 36 35 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34
```
