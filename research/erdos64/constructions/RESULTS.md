# Cubic constructions for Erdős–Gyárfás

## A graph avoiding the first five dyadic cycle lengths

The 9,068-vertex cubic graph specified by `sextet620.g6` and `sextet620.ports` has smallest dyadic cycle length 128. Consequently the cubic extremal function from García satisfies **f(6) ≤ 9,068**. His printed bound was 32,640. This construction does not decide the conjecture. [García, Sections 3–5](https://arxiv.org/html/2609.04686v1) · [620-vertex sextet graph data](https://houseofgraphs.org/data/cages/k3_g15_n620.g6)

At vertex i in the sextet graph, sort its three neighbors numerically. A port label of 0, 1 or 2 selects that zero-indexed neighbor as the special port of an H15 copy. A label of 3, 4 or 5 selects neighbor 0, 1 or 2 respectively for H7. Interchange of the other two ports gives isomorphic copies. There are 591 copies of H15 and 29 of H7.

The internal cycle lengths in H7 are 3, 5, 6 and 7. H15 adds 9 through 15. Any cycle crossing a joining edge visits each participating gadget just once, because the gadget has only three joining edges and the cycle uses an even number. Its projection is a simple cycle in the sextet graph. Every allowed transit length, including one outgoing joining edge, can be chosen independently. For H7 the transit interval runs from 3 or 4 to 7. For H15 it runs from 4 or 6 to 15. The smaller minimum applies exactly when the transit uses the special port.

Give the three half-edges of H7 weights 1, 2, 2 and those of H15 weights 1, 3, 3, placing 1 at the special port. The minimum transit length is the sum of the two participating half-edge weights. Giving each base edge the sum of its endpoint weights therefore makes the smallest crossing cycle length equal to the weighted girth of the base. Removing each edge in turn and running Dijkstra between its endpoints gives weighted girth 65. For example, the base cycle

```
617 610 589 557 460 386 390 176 177 396 395 469 567 591 613
```

lifts to every length from 65 through 217, including 128.

A human-checkable variant uses any connected cubic graph of girth g ≥ 4 with a cycle D longer than g. Point each vertex of D along D consistently, and every other vertex toward D along a shortest path. Use the pointed edges as the special ports of H15. Every g-cycle has at least one pointer leaving it, because D is the only directed cycle. The resulting construction has crossing cycle lengths at least 4g+2. Thus girth 16 suffices in place of García's girth 17 for an upper bound on f(6). Poláček's publicly available 702-vertex graph supplies a small base for this argument. [702-vertex base](https://houseofgraphs.org/data/cages/k3_g16_n702.g6)

## A smaller construction on the 702-vertex base

Replacing 468 vertices of Poláček's cubic graph by H15 and the other 234 by H7 gives **8,658 vertices**. This improves the 9,068-vertex upper bound on García's $f(6)$ above. Its minimum crossing-cycle length is 65. One base cycle, in order, is

```text
700 3 697 689 667 644 536 468 225 61 213 375 577 658 676 695
```

The corresponding lifted lengths comprise every integer from 65 to 184. The cells have no internal dyadic cycle, so the smallest dyadic cycle length is exactly 128. The calculation of weighted girth uses the complete base graph and tests every base edge. Port orientations and cell sizes were discovered by local search, and the separate verifier checks the final witness without using the search history. [Base data](polacek702.g6) · [Port assignment](polacek702.ports) · [Poláček's graph](https://houseofgraphs.org/data/cages/k3_g16_n702.g6)

```sh
python3 verify.py polacek702
```

## Three-port networks built from triangles

Start with one vertex carrying three free half-edges. To combine three previously built networks, arrange them at the vertices of a triangle, use two free half-edges of each for the joins, and retain the third for the exterior. A cubic Klee graph is obtained from K4 by repeatedly replacing a vertex by a triangle.

**Classification.** The only such three-port networks without an internal cycle of length 4, 8, 16 or 32 are the singleton, the triangle, H7 and H15, up to isomorphism and port permutations.

In the inductive step, a cycle using the joins must go around the triangle. Its length set is an integer interval whose upper end is the sum of the orders of the children. The four possible children have orders 1, 3, 7, 15. Their largest possible transit minima are 1, 2, 4, 6 respectively. For each of the twenty unordered multisets of three orders, test the interval from the sum of these largest minima through the sum of the orders. Only (1,1,1), (1,3,3), (1,7,7) lack a dyadic integer. The first two give the triangle and H7. In the last case both H7 children must use the transit of minimum 4. Otherwise the interval contains 8. This produces H15 uniquely.

Deleting any vertex v from any cubic Klee graph produces a three-port network of this kind. Induct on the number of vertex-to-triangle replacements. Deleting v outside the last triangle preserves an ordinary vertex replacement in the previous rooted network. If v belongs to the last triangle, the two remaining triangle vertices are singleton children, and the previous graph with its expanded vertex removed is the third child. The base case is K4 minus a vertex. Conversely any non-singleton pole in this family can be closed with a new vertex to yield a Klee graph.

It follows that **after deleting any one vertex, a cubic Klee graph of order greater than 16 retains a cycle of length 4, 8, 16 or 32**. Closing H15 gives sharpness at order 16.

**Sharp cycle length.** The smallest cubic Klee graph having none of the lengths 4, 8 or 16 has exactly **120 vertices**. Its edge list is `klee120.edges`. Thus 32 cannot be dropped from the deletion result. This also gives a 3-connected cubic planar example smaller than Exoo's published order-420 example. The 120 minimum applies only within Klee graphs. [Exoo, Section 2](https://arxiv.org/pdf/1403.5636)

To verify minimality, a pole with no forbidden internal cycles is represented by the three sets of attainable transit lengths through 16, including the outgoing join. Permutations of the three free ports identify permuted triples of sets. For three children record the external-to-left, external-to-right and left-to-right transit sets. Their left-to-right Minkowski sum gives all new internal cycle lengths. A parent transit either passes directly from one child to a neighboring child or detours through the third. Their corresponding Minkowski sums, truncated at 16, give the new signature exactly. Therefore retaining the smallest representative of each signature is lossless for this minimization. A new closing vertex works precisely when none of the three sets contains 3, 7 or 15. Enumerate the orders increasingly from the singleton. The first closure has order 119+1. An independent depth-first traversal of the reconstructed graph gives its counts at lengths 3 through 16 as

```
32 0 16 32 16 0 8 48 120 160 120 48 8 0
```

Both verifiers use only the Python standard library.

```sh
python3 /Users/edjez/_src/lefttosolve/work/erdos64/constructions/verify.py
python3 /Users/edjez/_src/lefttosolve/work/erdos64/constructions/klee.py
```
