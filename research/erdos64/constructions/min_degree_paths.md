# Longest-path search for minimum degree three

The [unmarked driver](verify_min_degree_paths.cpp) uses the [marked search engine](verify_marked_paths.cpp) with degree three required at every vertex. It chooses a longest path and explores exact deficit fillings at its certified endpoints. When a state has no deficient certified endpoint, the residual search may introduce vertices up to the ambient cap and never grants a degree-two allowance. The search arguments for mandatory neighbors and consecutive labels are given in the [marked census note](marked_paths.md).

Relabeling can now use either orientation of a rotated path and any first vertex. If a spanning path has the pair of chords of a previously refuted seed at its far end, relabeling by that path gives a completion of the earlier seed. That closes the current branch. Bounded path-finding and rotation fuel limit which relabelings can be found.

If there is a counterexample within the specified ambient cap, choose one with minimum order and then the fewest edges, before choosing its longest path. An edge between two vertices already known to have degree at least four cannot occur in this graph. Removing it would preserve minimum degree three. Thus the neighbors of a known excess vertex have degree exactly three, and a stored degree-three neighbor of an excess vertex cannot gain another edge. Nor can a stored cubic vertex have three excess neighbors. Each of those neighbors would retain degree at least three after deleting the cubic vertex, leaving a smaller counterexample.

The default cycle tests identify exactly when adding one or two edges gives a cycle of length 4, 8 or 16. `--also-32` also accepts positive evidence of a 32-cycle. It checks old simple paths of length 31 for one new edge and of length 30, avoiding the common vertex, for two new edges. These paths use segments of the numbered path and at most one known chord. Disjoint inclusive segments ensure that the exhibited path is simple. `--rotation32` additionally checks each exhibited spanning path for an edge between labels 31 places apart along that path. It also excludes the candidate at distance 31 from the chosen endpoint.

The optional `--defer-seeds` schedule postpones a root pair when it exceeds the current search budget. It then increases that budget for subsequent passes. Only completely refuted seeds join the relabeling bank. The budget can ultimately be removed, and a run may report success only when every root pair has closed.

## Reproduction

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -Wpedantic verify_min_degree_paths.cpp -o /private/tmp/erdos64-verify-min-degree-paths
/private/tmp/erdos64-verify-min-degree-paths --ambient 30 30
/private/tmp/erdos64-verify-min-degree-paths --also-32 --ambient 35 35
/private/tmp/erdos64-verify-min-degree-paths --also-32 --ambient 41 41 40 39 38 37 36 35 {1..34}
```

A zero exit status certifies all requested combinations of ambient cap and longest-path order. Exit status one prints an unresolved partial graph. Exit status two indicates invalid arguments. A partial sweep covers only the requested longest-path orders of a minimum-order, minimum-edge counterexample.

At path order 30 and ambient cap 30, the default run closed in 183,384 primary calls, with 131,761 expansions, 51,530 relabelings and 68 residual visits. The separate deferred-seed run closed the same case in 206,095 calls, with five deferrals.

At path order 35 and ambient cap 35, `--rotation32 --defer-seeds` refuted all 343 root pairs in 43.76 seconds wall time. It made 3,368,053 primary calls, with 2,711,123 expansions, 544,602 relabelings and 2,497 residual visits.
