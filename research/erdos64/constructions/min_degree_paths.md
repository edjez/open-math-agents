# Longest-path search for minimum degree three

The unrestricted census has since been extended through **42** vertices. [Complete order-42 replay bundle](min_degree_42/README.md)

**Finite result.** Every nonempty finite simple graph on at most 41 vertices and of minimum degree at least three contains a cycle of length 4, 8, 16 or 32.

The [unmarked driver](verify_min_degree_paths.cpp) uses the [marked search engine](verify_marked_paths.cpp) with degree three required at every vertex. It chooses a longest path and explores exact deficit fillings at its certified endpoints. When a state has no deficient certified endpoint, the residual search may introduce vertices up to the ambient cap and never grants a degree-two allowance. The search arguments for mandatory neighbors and consecutive labels are given in the [marked census note](marked_paths.md).

Relabeling can now use either orientation of a rotated path and any first vertex. If a spanning path has the pair of chords of a previously refuted seed at its far end, relabeling by that path gives a completion of the earlier seed. That closes the current branch. Bounded path-finding and rotation fuel limit which relabelings can be found.

If there is a counterexample within the specified ambient cap, choose one with minimum order and then the fewest edges, before choosing its longest path. An edge between two vertices already known to have degree at least four cannot occur in this graph. Removing it would preserve minimum degree three. Thus the neighbors of a known excess vertex have degree exactly three, and a stored degree-three neighbor of an excess vertex cannot gain another edge. Nor can a stored cubic vertex have three excess neighbors. Each of those neighbors would retain degree at least three after deleting the cubic vertex, leaving a smaller counterexample.

The default cycle tests identify exactly when adding one or two edges gives a cycle of length 4, 8 or 16. `--also-32` also accepts positive evidence of a 32-cycle. It checks old simple paths of length 31 for one new edge and of length 30, avoiding the common vertex, for two new edges. These paths use segments of the numbered path and at most one known chord. Disjoint inclusive segments ensure that the exhibited path is simple. `--rotation32` additionally checks each exhibited spanning path for an edge between labels 31 places apart along that path. It also excludes the candidate at distance 31 from the chosen endpoint.

The optional `--defer-seeds` schedule postpones a root pair when it exceeds the current search budget. It then increases that budget for subsequent passes. Only completely refuted seeds join the relabeling bank. The budget can ultimately be removed, and a run may report success only when every root pair has closed.

## Reproduction

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -Wpedantic /Users/edjez/_src/lefttosolve/work/erdos64/constructions/verify_min_degree_paths.cpp -o /private/tmp/erdos64-verify-min-degree-paths
/private/tmp/erdos64-verify-min-degree-paths --ambient 30 30
/private/tmp/erdos64-verify-min-degree-paths --also-32 --ambient 35 35
/private/tmp/erdos64-verify-min-degree-paths --also-32 --ambient 41 41 40 39 38 37 36 35 {1..34}
```

A zero exit status rules out each requested longest-path order for the minimum-order, minimum-edge counterexample described above. The complete sweep covers every possible longest-path order through 41. Exit status one prints an unresolved partial graph. Exit status two indicates invalid arguments.

At path order 30 and ambient cap 30, the default run closed in 183,384 primary calls, with 131,761 expansions, 51,530 relabelings and 68 residual visits. The separate deferred-seed run closed the same case in 206,095 calls, with five deferrals.

At path order 35 and ambient cap 35, `--rotation32 --defer-seeds` refuted all 343 root pairs in 43.76 seconds wall time. It made 3,368,053 primary calls, with 2,711,123 expansions, 544,602 relabelings and 2,497 residual visits.

The complete ambient-41 run with `--also-32` exited with status zero. It closed 6,260 initial pairs in 127,543,162 primary calls, with 101,212,941 expansions, 26,311,104 relabelings, 11,380 memo hits and 263,583 residual visits. It took 2,723.63 seconds wall time and 2,141.83 seconds user CPU time under Apple Clang 21.0.0 on arm64. The [full run log](min_degree_paths_41.log) records every path order and the native exit status.

| Path order | Initial pairs | Primary calls | Expansions | Relabelings | Residual roots | Residual visits | Longer-path prunes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 272 | 507,502 | 380,456 | 126,771 | 191 | 943 | 297 |
| 33 | 294 | 760,781 | 568,092 | 192,261 | 342 | 1,721 | 524 |
| 34 | 319 | 1,234,815 | 932,660 | 301,477 | 568 | 3,038 | 768 |
| 35 | 343 | 2,042,189 | 1,544,589 | 496,716 | 1,139 | 6,053 | 1,306 |
| 36 | 368 | 3,505,081 | 2,714,110 | 789,807 | 2,466 | 13,129 | 2,019 |
| 37 | 394 | 5,649,875 | 4,407,785 | 1,240,851 | 4,415 | 23,325 | 3,040 |
| 38 | 423 | 9,803,339 | 7,698,571 | 2,102,804 | 7,260 | 31,850 | 3,537 |
| 39 | 451 | 17,661,055 | 14,014,484 | 3,643,720 | 16,814 | 48,424 | 1,049 |
| 40 | 480 | 31,721,703 | 25,375,766 | 6,341,920 | 33,492 | 74,630 | 806 |
| 41 | 510 | 53,871,762 | 43,017,593 | 10,848,966 | 55,854 | 59,029 | 0 |

A separate ambient-25 sweep with `--no-rebase` completed with status zero under ASan and UBSan.
