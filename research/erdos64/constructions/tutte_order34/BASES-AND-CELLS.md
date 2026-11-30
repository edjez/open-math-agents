# Where an improvement on 370 could come from

## An averaging obstruction on girth-eight bases

Consider a cubic base \(B\) of girth exactly eight on \(n\) vertices. Use a multiset of \(m>0\) base 8-cycles in which every vertex occurs \(r\) times and each omitted incidence occurs at most \(cr\) times, for \(1/3\le c\le1\). Thus \(rn=8m\). Suppose every selected 8-cycle has minimum expanded transit at least 33.

For the seven-vertex cell, its contribution summed over the cycles that visit its vertex is at most \(r(3+c)\). For the 15-vertex cell it is at most \(r(4+2c)\). Indeed, the omitted incidence being marked raises its contribution by one or two respectively. The singleton and triangle have per-visit transits 1 and 2. For each of the four possible orders \(h\), its per-visit average is bounded by the same affine expression
\[
3+c+\frac{1+c}{8}(h-7).
\]
This is an equality for the two larger cells at their individual upper averages. With total order \(N\), summing gives \(33m\le r[n(3+c)+(1+c)(N-7n)/8]\). Therefore
\[
N\ \ge\ n\,\frac{16-c}{1+c}.
\]
For replacements using only seven- and 15-vertex cells, the maximum on each base 8-cycle is at least 56, so avoiding 32 requires its minimum to exceed 32. The hypothesis then holds automatically.

In particular, in a 2-arc-transitive cubic base of girth eight, all 8-cycles have uniform omitted-incidence counts, so \(c=1/3\) and \(N\ge47n/4\). This excludes every such base on at least 32 vertices for an improvement on 370 using seven- and 15-vertex cells. It also excludes any four-cell assignment on such bases in which all base 8-cycles have minimum transit above 32.

A second application is to the two-layer graphs \(I(k,j,l)\). Each layer is indexed by \(\mathbb Z/k\mathbb Z\), with step \(j\) in the first layer and \(l\) in the second, and vertical edges join equal labels. The shifts are nonzero and not of order two. A girth-eight graph has \(j\ne\pm l\), since equality gives a square. Hence
\[
u_0,u_j,v_j,v_{j+l},u_{j+l},u_l,v_l,v_0,u_0
\]
is a simple 8-cycle. Its \(k\) cyclic translates, counted with multiplicity, visit each vertex four times and omit each of its two same-layer neighbors twice. The vertical edge always belongs to these cycles. With \(c=1/2\) the lower bound is \(N\ge31n/3\), which is at least 372 for \(n\ge36\).

## The first alternate base

The combined cutoff is 370 across the old cell library on all cubic bases of girth at least eight and order at most 34. The cubic girth-eight Moore bound gives at least 30 vertices by taking two disjoint depth-three trees about an edge. Filtering the existing 546 order-30 girth-at-least-seven bases leaves one, and the explicit isomorphism in `girth8-30-isomorphism.json` identifies it with Tutte–Coxeter.

Snarkhunter 2.0b generated 30,368 connected cubic graphs of order 32 and girth at least seven. Independent BFS filtering retains none of girth eight or higher. At order 34 it generated 1,782,840 graphs and the same filter retains one. The raw graph6 record is `girth8-34.g6`; direct simple-path enumeration confirms girth eight and finds 78 8-cycles. The three omission counts are \((6,6,6)\) at 22 vertices and \((6,6,7)\) at 12 vertices. Exact integer knapsack maximization over all four orders gives a maximum aggregate 8-cycle minimum of 2496 at order 368, below the necessary 2574. This excludes the all-long 8-cycle regime on the unique order-34 base, including smaller cells. The remaining short windows split by the empirical 8-cycle orbits of sizes 24, 24, 12, 12 and 6. The ten restricted CNFs use only the 78 8-cycles and 102 10-cycles, and their LRAT proofs independently checked 3,353,299 reverse-unit-propagation steps. The scope is every assignment of the old cells on this base.

A distinct targeted screen considers connected cyclic covers of \(K_4\), \(K_{3,3}\), Petersen, Heawood, Möbius–Kantor, Pappus, Desargues and the dodecahedron on even orders 34 through 52. At each covering order the search normalizes the voltage coordinates along a spanning tree to zero. Multiplying all remaining voltages by a unit gives an isomorphic cover. The remaining voltages generate the cyclic group precisely when their greatest common divisor with its order is one. A lifted cycle of length below eight projects to a cyclically reduced closed walk of length below eight with voltage zero. A zero-voltage such walk conversely lifts to a reduced closed walk containing a cycle shorter than eight. This makes the screen exact for these quotient graphs. The 75 normalized choices of girth at least eight, possibly repeated up to graph isomorphism, all fail the summed 8-cycle bound for seven- and 15-vertex cells at order 368.

The GF(2) screen considered all 7,805 order-18 and 97,546 order-20 triangle-free cubic quotients. A binary covering of a triangle has a cycle of length 3 or 6, so a girth-eight binary cover has a triangle-free quotient. In girth at least four, a cyclically reduced closed walk of length at most seven is simple, since a repeated vertex would split it into two closed non-backtracking walks each containing a cycle of length at least four. Each short quotient cycle is therefore a linear equation requiring edge-voltage sum one. Exact elimination and enumeration of free coordinates gave one connected girth-eight lifted assignment at order 36 and ten at order 40, all excluded by the same 7/15 aggregate bound. The counts can repeat isomorphic covers.

## Necessary restrictions on a new cell through order 31

Use the previously checked finite statements that an at-most-one-defect minimum-degree-two graph through order 38, and an at-most-two-defect minimum-degree-two graph through order 30, contain a cycle of length 4, 8 or 16. For a three-port cell of order 23 through 31 avoiding those lengths, the following are necessary.

- Every pair of nonadjacent ports has a transit of length 4, 8 or 16. Adding an edge between those ports restores their degrees to three, and a forbidden cycle in the resulting graph uses the new edge. The remaining path has length 3, 7 or 15.
- Every pair of nonadjacent ports also has a transit of length 5, 9 or 17. Identify the two ports. There is at most one common neighbor by square-freeness. The merged vertex has degree at least three, and there are at most two degree-two defects, the third port and the common neighbor. If the common neighbor is the third port itself, it becomes a leaf, and deleting it leaves the merged vertex at degree two. The graph has order at most 30 in either case. A forbidden cycle cannot already exist in the cell, so it uses the merged vertex and lifts to a path of length 4, 8 or 16 between the two original ports. If a cycle edge at the merged vertex has two possible preimages, choose the preimage opposite to the other incident edge of the cycle.
- There is no bridge. One side after deleting a bridge contains at most one original port and has at most two defects. If the severed endpoint is itself a port, it becomes a leaf. Delete it and count the resulting deficiency at its internal neighbor instead. The side still has at least three vertices and is covered by the two-defect bound.
- A two-edge cut cannot leave a side with no original port. Two distinct severed endpoints would give just two defects on that side. If the endpoints coincide, the common endpoint becomes a leaf and deleting it leaves one defect. This again contradicts the two-defect bound.

Moreover, no bipartite three-port cell through order 38 avoids those lengths. If the two shores contain \(p\) and \(3-p\) ports, equality of their degree sums forces \(2p-3\) to be a multiple of three. Thus all ports are on one shore. Every path between two ports has even length, and hence every transit is odd. Adding an edge between any pair forces an even transit by the one-defect bound, a contradiction.

These restrictions target the first unknown cell orders 23, 25, 27, 29 and 31. Any more expensive cell whose three transit sets contain those of some orientation of an old cell can also be discarded in a construction search, because replacing it by the old cell only removes crossing cycle lengths.


## Single adjacent-pair repairs

In the 370-vertex witness, delete the two vertices of any edge and pair the resulting four incidences in any of the three ways. An old forbidden cycle cannot survive, so a new one has to use a new edge. Exact alternate simple-path searches test each new edge for a cycle of length 4, 8, 16 or 32. Over all 555 source edges, 525 pairs of joins are invalid as simple graphs, 980 first create a 4-cycle, 120 first create an 8-cycle, and 40 first create a 16-cycle. Thus every valid one-step repair fails. For the 45 inter-cell edges alone the respective counts are 15, 40, 40 and 40.
