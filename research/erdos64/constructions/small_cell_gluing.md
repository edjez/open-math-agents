# Density obstruction for cubic three-edge-cut expansions

Let a finite connected bridgeless cubic graph be an expansion of a cubic base. Each base vertex is either a singleton or a connected induced cell with three distinct degree-two ports. Each base edge joins two cells by one edge, and each port is used exactly once. For a singleton all three incident edges use its sole vertex. Suppose each cell has at most 23 vertices. Write \(n_1,n_3,n_{7,s},n_{7,a},n_{15}\) for the numbers of singletons, triangles, symmetric order-seven cells, asymmetric order-seven cells and order-fifteen cells, respectively.

**The expansion contains a cycle of power-of-two length if**
\[
17n_{15}+3n_{7,s}+n_{7,a}+11\ \ge\ 3(n_1+n_3).
\]
This holds at arbitrary base order and in every arrangement of the ports. If there is a cell outside the listed types, its internal dyadic cycle already gives the conclusion by the complete census through order 23. In particular, the statement applies to partitions of a connected 3-edge-connected cubic graph into connected shores of order at most 23 with three boundary edges each. A shore with more than one vertex has distinct ports in that setting. If two boundary edges touched one vertex, deleting that vertex from the shore would leave a nonempty set with at most two boundary edges. [Three-port spectra through order 22](three_port_census_22/README.md) · [Order-23 census](three_port_23/README.md)

## Transit intervals

A transit counts a simple internal path between the two ports plus one for the edge to the next cell. The singleton contributes one. A simple base cycle chooses one pair of ports at each visited vertex. Its lifted lengths contain the full integer interval \([L,U]\), where \(L\) and \(U\) are the sums of the lower and upper transit endpoints. Indeed, the sum of integer intervals has no gaps, and the chosen paths lie in disjoint cells. Linking them cyclically by the base edges makes a simple cycle as soon as the total length is at least three.

For a visit using a pair with transit interval \([l,h]\), put \(s=h-2l\). The sum \(T\) of the three possible slacks at one cell is independent of the incident-edge order.

| Cell | Transit intervals | \(T\) |
|---|---|---:|
| Singleton | [1,1], [1,1], [1,1] | −3 |
| Triangle | [2,3], [2,3], [2,3] | −3 |
| Symmetric order seven | [3,7], [3,7], [3,7] | 3 |
| Asymmetric order seven | [3,7], [3,7], [4,7] | 1 |
| Order fifteen | [4,15], [4,15], [6,15] | 17 |

If the contraction has parallel edges, their two cells yield a two-vertex base cycle. Both cells cannot be singletons because the expansion is simple. For every remaining pair of profiles the summed interval contains 4, 8, 16 or 32, as checked by the Lean bigon table. A four-vertex base cycle also lifts to one of these lengths unless its profile multiset consists of three singletons and one triangle, or one singleton, two triangles and the [4,7] visit in the asymmetric order-seven cell. A triangle-free *cell library* thus makes a four-cycle of the contraction an immediate obstruction.

## Averaging on the base

In the remaining case the contracted graph is simple. It is bridgeless since any bridge in the contraction would give a bridge in the expansion. Let \(\mathcal E\) be the family of even edge subsets of the base. Every edge occurs in precisely half its members. To see this, choose a cycle through the edge and toggle its edge set. This is a bijection of \(\mathcal E\) reversing membership of that edge.

Give the half-edge at a cell weight \(T-2s\), where \(s\) is the transit slack for the **other** two edges. Give a base edge the sum of its half-edge weights. The sum of all three half-edge weights at a cell is \(T\). On a cycle the two used half-edges at a cell sum to twice the used transit slack. The base therefore has total edge weight \(S=17n_{15}+3n_{7,s}+n_{7,a}-3(n_1+n_3)\), and each simple base cycle has weight \(2(U-2L)\).

The average weight of an even edge subset is \(S/2\). Each nonempty even edge subset is a union of vertex-disjoint simple cycles since the base is subcubic. If every simple base cycle had negative weight, every nonempty even edge subset would have negative weight. Hence \(S\ge0\) yields a base cycle of nonnegative weight and \(U\ge2L\). The least power of two at least \(L\ge3\) belongs to \([L,U]\) and lifts to the expansion.

In fact that power of two is at most \(2L-2\). When \(L\) is a power of two the claim is immediate. Otherwise the preceding power of two is at most \(L-1\). An expansion avoiding all powers of two thus has \(U-2L\le-3\) on every simple base cycle. Consequently, if \(M=|\mathcal E|\), the same averaging gives
\[
S\le -12(1-1/M).
\]
For a connected simple cubic base with \(b\) vertices, the fundamental cycles of a spanning tree give \(M=2^{b/2+1}\). Every simple cubic base has at least four vertices and thus at least eight even edge subsets. The total slack is even because all five cell slacks are odd and the base has an even number of vertices. The bound forces **total slack at most −12** at every connected base order.

## Lean proofs

The finite-cell library names five concrete graph templates and gives 144 explicit simple paths. Lean checks their adjacency, distinct vertices, endpoints, and lengths for every ordered pair of different ports and every length in its prescribed transit interval. The main theorem, `Erdos64ConcreteExpansion.Expansion.contains_dyadic_of_slack`, takes a connected bridgeless base, a port indexing, disjoint injective graph homomorphisms for its cells, adjacency across each connecting edge, and the density inequality. It constructs the cyclic ordering and every transit window used by the proof. The ambient graph may have additional vertices and edges. The theorem applies at arbitrary base order and for every port assignment. The independent exhaustive census identifies which small shores have these shapes. Lean also checks the sharper bound involving the number of even edge subsets. Its spanning-subgraph argument shows that each extra edge at least doubles their number.

[Explicit templates and path certificates](../lean/Erdos64CellTemplates.lean) · [Main theorem](../lean/Erdos64ConcreteExpansion.lean) · [Cycle lifting](../lean/Erdos64GluingWindows.lean) · [Profiles](../lean/Erdos64SmallCells.lean) · [Even-subgraph averaging](../lean/Erdos64BridgelessWeights.lean) · [Incidence identities](../lean/Erdos64WeightedGluing.lean) · [Axiom audit](small_cell_gluing_axioms.txt)
