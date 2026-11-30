# Independent audit of the two structural obstructions

Both arguments hold for a finite connected simple cubic base with the stated five-cell library and arbitrary bijections from base incidences to port labels. The square-factor check found zero surviving quotients on at most seven squares. The contraction preserves the full expansion, including the attachment at each individual exterior port. [Square-factor proof](../square_factor_exclusion.md) · [Contraction proof](../global_k23_contraction.md)

## Square-factor census

The replay starts with the edges and three ports of each template. For each assignment of its three ports, a depth-first search lists the lengths of all simple paths between each pair. Length counts vertices, so a singleton contributes one even though its three port labels coincide. A closed traversal through distinct cells has one joining edge per visited cell. Its length is therefore the sum of these vertex counts. Each disjoint square contributes a freely chosen arc, and distinct squares use disjoint cells. [Template definitions](../../../lean/Erdos64CellTemplates.lean) · [Independent checker](check.py)

Filtering the four-corner assignments leaves 4 labelled order-6 squares and 12 labelled order-14 squares. Their two-arc unions give the 12 transit classes in the proof. Testing the short cycles of the diamond separately rules out a chord. For a pair of joining edges the only locally surviving assignments use two order-6 squares, with adjacent corners at one end and opposite corners at the other. The triangle cell avoids the first pair and belongs to the second. Two disjoint doubled pairs at one square would partition its corners into two adjacent pairs or two opposite pairs, contradicting this requirement. Three parallel edges are also impossible. Among their three pairs, two must be adjacent at each side, so at least one pair is adjacent at both sides.

The resulting quotient has a matching of doubled edges. For each possible matching size, fix its pairs to be 01, 23, and so on, which every matching admits by relabelling. Generate all remaining simple edges that complete degree four counting multiplicity. For every resulting support, try every possible set of order-14 squares outside the matching. The triangle constraints require at most one order-14 vertex and opposite incidences at every order-6 vertex. Each 4-cycle requires exactly one order-14 vertex. A triangle cannot use a doubled edge because its third-vertex incidence cannot be opposite to both copies. The checker tries all three opposite-pair partitions at every order-6 square. At the two ends of each doubled edge exactly one of the doubled incidence pairs must be opposite.

| Number of squares | Supports with the doubled matching fixed | Survivors |
|---:|---:|---:|
| 1–3 | 0 | 0 |
| 4 | 1 | 0 |
| 5 | 3 | 0 |
| 6 | 50 | 0 |
| 7 | 825 | 0 |

These counts cover all 879 support graphs in this labelling convention and require no classification of connected small graphs. The checker also accepts the 26-vertex incidence graph of the order-three projective plane as a positive control for the necessary quotient constraints. That control makes no assertion about its full expansion. [Replay output](replay.txt)

## Global contraction

The three square constraints of the labelled (K_{2,3}) leave precisely two cell-kind assignments, exchanged by swapping the branches. A tip-to-tip edge closes a triangle through the triangle branch with an available lifted cycle of length four. Testing the two squares that would arise from a shared exterior neighbor excludes all five cell kinds and all its port assignments. Once the three exterior neighbors are distinct, contracting the connected patch decreases base order by four, preserves every outside degree and creates neither a loop nor parallel edges.

To check the graph identification directly, label the triangle (t_0,t_1,t_2), its corresponding tips (x_0,x_1,x_2), and the singleton branch (b). The template labelling (0,1,2,3,4,5,6) maps to (t_0,t_1,t_2,x_0,x_1,x_2,b). This identifies all nine internal edges and places ports (3,4,5) at the tips. The checker compares the complete internal edge sets and port lists for every triangle labelling and exterior-port ordering, giving 36 identifications. The outside map is the identity, so the original three exterior links agree individually. For the Lean ambient-graph convention, the construction reuses exactly the same specified expansion subgraph inside the ambient graph, whose additional edges stay in place. [Ambient expansion definition](../../../lean/Erdos64ConcreteExpansion.lean)

Run `python3 check.py` from this directory with ordinary Python 3.10 or later and assertions enabled. The checker uses only the standard library.
