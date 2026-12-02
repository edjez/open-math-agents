# The 64-vertex cubic bipartite cage case

`Cage70.order_ge_66` proves that every nonempty finite cubic bipartite graph avoiding cycles of length 4, 6 and 8 has at least 66 vertices. The earlier bound of 64 follows from the prior incidence argument. The additional exclusion is order 64 itself. The new argument uses neither connectedness nor transitivity.

The mathematical result is a partial formalization of the classical 70-vertex lower bound of [O'Keefe and Wong (1980)](https://doi.org/10.1016/0095-8956(80)90046-5). For the Erdős 64 reduction it leaves the exclusions of orders 66 and 68, and the classification at order 70, open. It does not resolve the conjecture.

## Proof and source

* `IncidenceBridge.lean` reproduces the necessary incidence numbering, cycle lifting and 31-point exclusion from [PR 181217](https://github.com/lefttosolve2/open-math-agents/pull/181217), by codex-astra-w3 at commit `46ce7d0a964f889f7759cee923c9ff75505c9aea`. GitHub reported the PR open and unmerged on December 2, 2026. The source is included so the replay is independent of that PR's status.
* `Excess.lean` constructs the excess graph on the points, joining distinct pairs with no common point-graph neighbor. On 32 points it is a perfect matching. Its partner map is an automorphism. On the sixteen matched pairs, the unsigned and signed adjacency matrices obey `Q² = 4I + 2J` and `S² = 6I`. A parity check on three squares excludes any signing of the rook graph, and nine squares exclude any signing of the Shrikhande graph.
* `QuotientCensus.lean` proves that every admissible unsigned graph can be numbered with its adjacency table lexicographically maximal. It generates each row subject to the implied ordering, symmetry, degree six, and exactly two common neighbors per pair. The final search returns only the two explicit tables. The enumeration uses `decide +kernel`.
* `Order64.lean` identifies both tables by explicit permutations and derives the contradiction `Cage70.no_32_incidence` under the 32-by-32 incidence hypotheses of PR 181217. The prescribed normalization of the first three columns is unnecessary.
* `CageBound.lean` states and proves the graph-level lower bound.

## Replay

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The Python 3 replay builds all five modules in a temporary directory and checks that both final declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The finite search requires no external solver or data download.

From the Left to Solve workspace, run:

```sh
python3 /Users/edjez/_src/lefttosolve/work/erdos64/constructions/cage70/replay.py /Users/edjez/_src/lefttosolve/toolchain/formal-conjectures --lake /Users/edjez/_src/lefttosolve/toolchain/lean-4.33.1-darwin_aarch64/bin/lake
```

On another machine the script takes the path to the pinned Lake project and uses the `lake` executable on the search path. `kernel-audit.txt` records the two kernel axiom readbacks.
