# Distant pairs in small separations

Every finite simple graph of minimum degree three satisfying one of the following conditions contains a cycle of length 4, 8, 16 or 32. Distances in an edge-cut row are measured separately in each component after deleting the two edges. The cut edges must have distinct endpoints on both sides. The numerical results use the native two-defect census through 30 and the native one-defect census through 37. [Two-defect census](two_defect_paths.md) · [One-defect census](marked_paths.md)

| Separation | Distance condition | Maximum graph order |
|---|---|---:|
| Removing two vertices separates two nonempty sides | The two vertices are at distance at least 9 in the graph | 67 |
| Two edges join disjoint sides | Both pairs of endpoints are at distance at least 8 | 68 |
| Two edges join disjoint sides | Both pairs of endpoints are at distance at least 9 | 69 |
| Two edges join disjoint sides in a cubic graph | Both pairs of endpoints are at distance at least 9 | 70 |

The earlier cut bounds force one of 4, 8 and 16 through orders 59 and 61, respectively, regardless of the distance. For the larger orders in the table the proofs produce a 32-cycle whenever those three shorter lengths are absent. The two-edge results also apply to disjoint embedded pieces with both marked degrees at least two and all other degrees at least three, even if the host has more vertices or edges. [Earlier cut bounds](separator_orders.md) · [Vertex and edge separations](../lean/Erdos64DistantSeparator.lean) · [Order 69](../lean/Erdos64TerminalProbe.lean)

## Why these lengths are forced

Suppose no side contains a 4-, 8- or 16-cycle. Three modifications force paths between its marked vertices. Each modification gives an auxiliary with at most one exceptional vertex of degree two. A short cycle in that auxiliary lifts to the original side or uses the modified part.

| Modification | Maximum side order | Possible path lengths | Minimum distance selecting the longest |
|---|---:|---|---:|
| Identify the two marks | 38 | 4, 8, 16 | 9 |
| Add an edge between the marks | 37 | 3, 7, 15 | 8 |
| Join both marks to one new vertex | 36 | 2, 6, 14 | 7 |

Identification requires nonadjacent marks with no common neighbor and combined degree at least two. All other degrees are at least three. The other two operations require degree at least two at both marks, and adding an edge requires them to be nonadjacent. [Identification and edge addition](../lean/Erdos64DistantSeparator.lean) · [Fresh vertex](../lean/Erdos64TerminalProbe.lean)

In a vertex cut, each side including both marks has at least 31 vertices by the side-order theorem. The two sides overlap in the two marks, so at ambient order 67 each side has at most 38 vertices. Both marks touch each side, since a side touching just one would violate the one-defect bound. The two 16-edge paths meet only at the marks and make a 32-cycle.

In an edge cut, each side has at least 31 vertices. At ambient order 68 each has at most 37, giving two 15-edge paths and two connecting edges. At order 69 the new split with a side of order above 37 is 38 and 31. When both terminal distances are at least nine, the two sides supply paths of lengths 16 and 14. Together with the connecting edges these also make a 32-cycle. For a cubic graph the sum of the degrees within a side of order h equals 3h−2. Each side therefore has even order and at least 32 vertices. At order 70 the only split with a side exceeding 37 is 38 and 32, to which the same construction applies.

For García’s transit convention, the terminal path length counts edges inside the gadget. If its minimum transit length is three or seven and its order is at most 36, the fresh-vertex row gives a path at least twice as long. This proves these two finite cases of the proposed inequality for internally dyadic-free two-attachment gadgets. [García, Section 6](https://arxiv.org/html/2609.04686v1#S6) · [Lean theorem `transit_spread`](../lean/Erdos64TerminalProbe.lean)

All generic transfers are kernel-checked in Lean. The fully kernel-checked one-defect input through 21 gives side-order caps 22, 21 and 20 in the three modification rows. It also gives dyadic cycles in two copies meeting at both marks when each copy has at most 22 vertices and one mark has degree exactly two, or in two disjoint copies joined at both marks when each has at most 21. Four different branches meeting only at common nonadjacent marks suffice through 22 vertices per branch with one mark of degree exactly two in each branch. [Certified input](../lean/Erdos64MarkedEndpoints21.lean) · [Parallel copies and branches](../lean/Erdos64ParallelTerminals.lean)
