# A finite obstruction for repeated cubic three-edge sums

**Theorem.** Take any tree of connected simple cubic graphs of orders at most 14. For each edge of the tree reserve one distinct vertex in each incident graph. Join two adjacent factors by deleting their reserved vertices and matching the three resulting incidences on one side bijectively to the three on the other. Perform all these three-edge sums, with arbitrary matchings. If the resulting graph has more than 16 vertices, deleting any one vertex still leaves a dyadic cycle of length at most 128. There is no bound on the number of factors.

**Rooted formulation.** A pole has three numbered free half-edges. Start with a singleton carrying three free half-edges. An operation chooses a cubic base B of order at most 14 and a distinguished vertex r. Remove r and retain the three corresponding half-edges for the exterior. At every other vertex v of B substitute an arbitrary pole obtained earlier, using its three free half-edges in any orientation. Attach the half-edges prescribed by the edges of B. Thus singleton choices leave vertices unexpanded.

A transit length is the length of an internal simple path between two specified ports, plus one. This convention counts joining edges correctly around a cycle. A singleton gives transit one between any two different half-edges at its sole vertex. If a rooted network has no internal dyadic cycle through 128, its order and its three transit sets must be one of the five rows below. Write [a,b] for all integers from a through b. The three entries can be permuted.

| Order | Transit sets |
|---:|---|
| 1 | {1}, {1}, {1} |
| 3 | [2,3], [2,3], [2,3] |
| 7 | [3,7], [3,7], [4,7] |
| 7 | [3,7], [3,7], [3,7] |
| 15 | [4,15], [4,15], [6,15] |

**Induction.** If a child contains a forbidden cycle, it survives as an internal cycle of the parent. Otherwise, all children belong to the table by induction. Every simple cycle of the parent using a joining edge visits each child at most once, since a visited child has only three incidences to the exterior and the cycle uses an even number of them. The crossing cycles project exactly onto the simple cycles of B minus r. For a base cycle, summing the lower and upper endpoints of the corresponding child transit sets gives its complete interval of attainable cycle lengths. A choice at one child is independent of all the others. A path between two distinct external ports similarly projects to a simple path between the respective neighbors of r. Including the two edges to r to close such a path is an alternative way to see the projection. All these assertions also apply to the singleton row. These are applications of García's window lemma. [García, Section 3](https://arxiv.org/html/2609.04686v1)

**Finite step.** For each connected cubic base in the House of Graphs census through order 14, delete each possible r in turn. Try the nine oriented table rows at every remaining vertex. Two interval endpoints that depend on the distinguished port require three orientations each, and the three symmetric rows require one each. Reject an assignment as soon as a base cycle's attainable interval contains a dyadic length. Any completed assignment has at most 13·15 = 195 vertices, so all relevant dyadic lengths are at most 128. For each survivor enumerate all simple base paths between port pairs, compute their intervals, and union the intervals for each pair. This produces the same table and orders above. [Source census](https://houseofgraphs.org/Cubic)

The table gives counts of assignments in the census labeling, including the choice of r, after the internal cycle test.

| Base order | Bases | Triangle | Asymmetric order 7 | Symmetric order 7 | Order 15 |
|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 4 | 12 | 0 | 12 |
| 6 | 2 | 0 | 12 | 12 | 12 |
| 8 | 5 | 0 | 2 | 2 | 10 |
| 10 | 19 | 0 | 0 | 0 | 12 |
| 12 | 85 | 0 | 0 | 0 | 5 |
| 14 | 509 | 0 | 0 | 0 | 2 |

For pruning, say a partial assignment has lower sum a and upper sum b on one cycle, with m child visits unassigned. Test all splits of m among the four available orders 1,3,7,15. Give each unknown visit the largest lower endpoint possible for its order, namely 1,2,4,6 respectively. If even this optimistic interval contains a dyadic length for every split, every actual completion is impossible. The verifier precomputes this test as a threshold on b for each pair (m,a). When m is zero it is the exact test.

**Closing the argument.** Root the tree of factors at the factor containing the vertex v to be deleted. That factor's distinguished vertex is v. Every other factor's distinguished vertex is the one reserved toward its parent. Expanding from the leaves gives exactly the rooted construction above with its three free half-edges at the neighbors of v. If there were no surviving forbidden cycle, the punctured graph would have at most 15 vertices. This proves the claimed vertex-deletion obstruction.

The concatenated input `cubic4-14.g6` consists of the six files cub04.g6 through cub14.g6 in the House of Graphs cubic census. The verifier checks the base count at each order, checks that each surviving network has order at most 15 and tests its path signature. It returns success only when the aggregate counts match. Run it without disabling assertions.

```sh
clang++ -O3 -std=c++17 verify_three_edge_sums.cpp -o verify-erdos64-three-edge-sums
./verify-erdos64-three-edge-sums cubic4-14.g6
```
