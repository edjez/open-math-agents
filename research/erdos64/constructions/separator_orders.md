# Minimum orders on the two sides of a small cut

Let G be a finite simple graph of minimum degree three with no cycle of length 4, 8 or 16. Write L for an order through which the finite cycle theorem is known with at most t exceptional vertices of degree two, where t is 0, 1 or 2. A nonempty side A of a vertex separation with boundary S, where |S|≤t, satisfies **|A ∪ S|≥L+1**.

To see this, keep the induced graph on A together with S. Every vertex in A retains all its neighbors, so this induced graph has at least four vertices and every possible degree exception belongs to S. Repeatedly remove a vertex of degree zero or one. It uses one of the exceptional slots and its removal creates at most one new exception. There is always an ordinary vertex of degree at least three before a removal, since there are at most two exceptions. The nonempty graph left after pruning has the required degrees and is a subgraph of G. Applying the finite theorem to it proves the bound. The Lean proof works for any property preserved by embedding in a larger graph. [Pruning lemma](../lean/Erdos64TwoCore.lean) · [Cut lemmas](../lean/Erdos64SeparatorOrders.lean)

For a separation into two nonempty sides, applying the bound twice gives |G|+|S|≥2L+2. For an edge cut, the exceptional vertices on a given side are only the endpoints of removed edges on that side. The sides are disjoint, so the analogous bound is the sum of their two finite cutoffs plus two. In a cut using at most two edges, neither side can have one vertex (it would lose at least three edges) or two vertices (their total degree is at least six and at most two incidences are internal).

| Type of cut | Minimum host order |
|---|---:|
| One separating vertex | 75 |
| Two separating vertices | 60 |
| A bridge | 76 |
| Two separating edges | 62 |
| Two separating edges sharing an endpoint on one side | 69 |

The constants use the native one-defect census through 37 and the two-defect census through 30. The transfer lemmas are kernel-checked. In particular, a connected graph of minimum degree three on at most **59** vertices avoiding the three lengths remains connected after deleting any two vertices. [One-defect census](marked_paths.md) · [Two-defect census](two_defect_paths.md)

For an actual bridge the proof uses its two endpoint components after deleting the edge. Combining this result with the existing kernel-checked order-21 one-defect theorem gives the unconditional declaration `bridge_through_43`. Every finite simple graph of minimum degree three with a bridge and at most 43 vertices contains a cycle of length 4, 8 or 16. [Lean proof](../lean/Erdos64BridgeOrder.lean)
