# Two exceptional vertices on a longest path

Every finite simple graph on at least three and at most **30** vertices, with minimum degree two and at most two vertices of degree two, contains a cycle of length 4, 8 or 16. A separate exhaustive run through order 27 permits adjacent marks and extra degree at a marked vertex and uses no vertex- or edge-minimality tests. These finite calculations were performed in C++.

For a finite simple graph of minimum degree three that becomes bipartite after deleting one vertex, this gives a cycle of length **4, 8, 16 or 32 through order 92**. The structural implication is verified in Lean. The finite hypothesis at order 30 is supplied by the native census. [Quantitative projection](../lean/Erdos64ApexProjection.lean) · [Census program](verify_two_defect_paths.cpp)

## Exhausting the graphs

Fix an ambient order bound and the order of a longest path. If a degree-two vertex is an endpoint of a longest path, label such a path starting at that vertex and consider each position of the second mark, including outside the path if there is room. If no mark is such an endpoint, choose any longest path and demand degree three at every exhibited endpoint of a path on these labels. The residual search may assign two degree-two allowances as it encounters deficient vertices, including vertices outside the path. In unrestricted mode an ordinary vertex may also occupy either allowance, which covers graphs with fewer than two actual defects.

Each exhibited endpoint has all its neighbors within the path labels. Rotations and reversal exhibit more endpoints. A deficient endpoint needs one or two more neighbors. The program tries all sets of the required size. For a single new edge a preexisting simple path of length 3, 7 or 15 rules out its addition. If two edges share the newly completed endpoint, a path of length 2, 6 or 14 between their other ends, avoiding the common endpoint, also rules out that pair. Replacing a path with another path on the same labels can put the two marked vertices at a relative position already exhausted for the same path and ambient order. The unrestricted and order-30 runs use this rule. The order-28 run disables it.

When the exhibited endpoints have enough neighbors, the search completes any deficient vertex by choosing old and new neighbors. New labels are interchangeable before their first use. A path longer than the designated longest path closes the branch. Bounds on rotations, path detection and memoization affect the amount of pruning. A surviving completed graph would stop the program and print its edges. [Shared path and cycle routines](verify_marked_paths.cpp)

For the critical search, minimize a hypothetical counterexample first by order and then by edge count. The one-defect census covers fewer than two actual defects. The two true degree-two vertices cannot be adjacent, each of their neighbors is cubic, and no edge joins two vertices already of degree at least four. These restrictions are hereditary tests on the *known edges of a completion*. They are disabled by the unrestricted option. [Degree reductions](small_defect_structure_two_marks.md) · [One-defect census through order 37](marked_paths.md)

| Ambient cap | Mode | Search calls | Residual roots | Residual states |
|---:|---|---:|---:|---:|
| 27 | Unrestricted | 30,372,678 | 120,698 | 231,705 |
| 28 | Critical, position reuse disabled | 40,637,801 | 214,870 | 408,341 |
| 30 | Critical, position reuse enabled | 92,262,306 | 310,645 | 714,438 |

[Order-27 transcript](two_defect_paths_unrestricted_27.log) · [Order-28 transcript](two_defect_paths_28_no_rebase.log) · [Order-30 transcript](two_defect_paths_30.log)

## Transfer to larger graphs

If deleting an apex from a square-free graph gives a bipartite graph, the pair-selection construction yields a graph H with at most two degree-two vertices. Every cycle of H lifts to a simple cycle of twice its length in the host G, and

\[
3|V(H)|\le 2\left\lfloor(|V(G)|-1)/2\right\rfloor+2 .
\]

A two-defect bound through L therefore applies to apex graphs through order \(2\lfloor 3L/2\rfloor+2\). The projection and the removal of degree-zero and degree-one vertices are independent of a particular finite bound. [Projection](../lean/Erdos64ApexProjection.lean) · [Pruning lemma](../lean/Erdos64TwoCore.lean)

A separate one-defect transfer applies to a nonempty independent set containing at least half of the vertices. It is enough that each vertex in this set has degree at least three. The native one-defect bound through 37 gives the same four cycle lengths through order **113** for this family. In graphs of minimum degree three it also applies to every even-order bipartizing-apex graph through **112**, every apex with at most three cubic neighbors through **113**, and every apex with at most seven cubic neighbors through **112**. The seven-neighbor argument includes the apex on the supplier side in the balanced case. [Parameterized Lean proof](../lean/Erdos64ApexShoreBudget.lean) · [One-defect calculation](marked_paths.md)

## Separators in a smallest counterexample

The following restriction does not depend on the ambient order cap. In a smallest two-defect counterexample every vertex separation of order at most two has exactly two separator vertices and puts one genuine mark on either side. Thus joining the two marked vertices leaves a connected graph after any two or fewer vertices are deleted. For the proof, take a nonempty side A with boundary contained in S. The graph on A together with S preserves all degrees in A. If the number of exceptional vertices in A plus the size of S were at most two, the two-core lemma would extract a smaller graph with the required degree bounds. Apply this to both sides and count the two marks. [Lean proof](../lean/Erdos64MarkedSeparators.lean)

## Reproduction

With a C++17 compiler, run the following commands from the directory containing this note.

```sh
clang++ -std=c++17 -O3 -DNDEBUG verify_two_defect_paths.cpp -o /tmp/verify-two-defect-paths
/tmp/verify-two-defect-paths 27 --unrestricted
/tmp/verify-two-defect-paths 28 --no-rebase
/tmp/verify-two-defect-paths 30
```

An optional second positional argument selects a single longest-path order. Each transcript contains one row for each such order. The order-28 run recorded its three search counters before the common output format was introduced. Its position-reuse counter is identically zero.
