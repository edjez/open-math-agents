# A cycle-length bound for bipartite graphs of minimum degree three

Every nonempty finite simple bipartite graph on at most **77 vertices**, with minimum degree at least three, has a cycle of length 4, 8, 16 or 32. Ducoffe and Dumitru verified the conjecture for bipartite graphs through order 66 and general graphs through order 40. The proof below uses their general result for auxiliary graphs of minimum degree three. [Theorem 5.1](https://arxiv.org/html/2609.28594v1#S5)

## Projection

Let the smaller color class have m vertices. Keep exactly m suppliers from the opposite class, giving each supplier any three of its neighbors on the smaller side. Apply the polynomial pair-selection lemma with one receiver exempt. Some supplier selects a pair, every supplier selects zero or two of its neighbors, and every other receiver has zero or at least three selected incidences. Two repeated pairs already give a 4-cycle. Otherwise the active pairs form the edges of a simple graph on the active receivers. A cycle lifts to twice its length because different edges have different suppliers and the two color classes are disjoint.

If the exempt receiver is a leaf, delete it. Its neighbor now has degree at least two, and every other remaining vertex has degree at least three. Thus the projection H has a distinguished vertex z of degree at least two, with all other vertices of degree at least three. It has at most m edges. Writing s for its vertex count and e for its edge count gives 3s−1 ≤ 2e ≤ 2m. If z has degree exactly two, define the ordinary excess as the sum of deg(v)−3 over v≠z. Then 3s plus this excess equals 2e+1. [Polynomial selection](../lean/Erdos64Polynomial.lean) · [Lean projection, excess formula and census transfer](../lean/Erdos64BipartiteBudget.lean)

An unrestricted census through order L for graphs with one possible degree-two vertex therefore proves the bipartite case through order 2⌊(3L+1)/2⌋+1. For L=25 the bound is 77. The unrestricted enumerator visited 81,405,332 states through order 25 and found no graph avoiding 4-, 8-, and 16-cycles. The resulting projected cycle lifts to length 8, 16 or 32. [Unrestricted enumerator](small_min_degree.cpp)

## Independent boundary check through order 75

Here m ≤ 37. If H has minimum degree at least three then s ≤ 24, so the published general result applies. Otherwise z has degree two and 3s plus the ordinary excess is at most 75.

| Projected order | Sufficient census | Result |
|---|---|---|
| s ≤ 23 | One mark of degree at least two, all other degrees at least three | 15,323,418 states, no witness |
| s = 24 | Mark of degree two and ordinary excess at most three | 26,404,774 sequential states and 44,951,290 independent whole-neighborhood states, no witness |
| s = 25 | Mark of degree two and every other degree exactly three | Included in the census through order 33 |

In each case H has a 4-, 8-, or 16-cycle. These are the only dyadic lengths possible through order 25. The projection then gives a cycle of length 8, 16 or 32 in the original graph. The Lean theorem checks the deduction from the finite assertions; the census runs are external. [Unrestricted enumerator](small_min_degree.cpp) · [Bounded-excess enumerator](bounded_excess.cpp) · [Independent verifier](verify_bounded_excess.cpp) · [Cubic-away-from-the-mark census](one_defect.md)

The bounded-excess enumerator follows the same completion argument as the unrestricted search. A smallest-edge counterexample with a true degree-two root can be restricted to that root's component. Deleting an edge between two ordinary vertices both above their targets preserves all degree lower bounds and lowers excess. Thus no such edge is needed in an edge-minimal witness. At each vertex the search adds just enough incident edges to meet its target. Old vertices that previously met their target remain available. Giving one more edge to an ordinary vertex already of degree at least three consumes one unit of excess. Fresh neighbors receive consecutive labels. Following the edges of a putative witness either reproduces its rooted component or completes a qualifying subgraph earlier.

The independent verifier finishes an active vertex of highest current degree, trying all compatible sets of old neighbors at once. It checks for paths of length 2, 6 or 14 between neighbors with the active vertex omitted, which rules out exactly the newly closed forbidden cycles. It checks the same excess bound without the first search's adjacent-surplus pruning.

Run from this directory.

```sh
clang++ -std=c++17 -O3 small_min_degree.cpp -o small-min-degree
./small-min-degree 25
clang++ -std=c++17 -O3 bounded_excess.cpp -o bounded-excess
./bounded-excess 24 3
clang++ -std=c++17 -O3 verify_bounded_excess.cpp -o verify-bounded-excess
./verify-bounded-excess 24 3
```

For unequal color classes an extra supplier removes the exceptional receiver. This gives a minimum-degree-three projection on at most ⌊2(m+1)/3⌋ vertices. Thus m ≤ 60 suffices, independently of the size of the larger class, using the published general bound through order 40. In that wider range the lifted cycle can also have length 64. [Lean proof](../lean/Erdos64StrictCut.lean)
