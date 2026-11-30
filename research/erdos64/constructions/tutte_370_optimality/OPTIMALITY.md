# Optimality of order 370 within the four-cell Tutte–Coxeter construction

The minimum order of a Tutte–Coxeter substitution avoiding cycles of lengths 4, 8, 16 and 32 is **370** when each base vertex receives a singleton, triangle, one of the two enumerated seven-vertex cells, or the enumerated 15-vertex cell. All assignments of the three base incidences to the ports are allowed. The conclusion is restricted to this base and this cell library.

The [370-vertex graph](tutte_370.g6) is verified by [tutte_370.py](tutte_370.py). For the lower bound, thirteen independently replayable LRAT refutations exclude every assignment of order at most 369. The checker verifies 7,926,692 reverse-unit-propagation steps across these traces. The proof is a finite CNF certificate with a combinatorial coverage argument.

## Reduction to cycle windows

A simple cycle that exits a cell crosses its three-edge cut an even number of times. It uses exactly two joining edges and visits the cell in a single simple path. Its projection is a simple base cycle. Conversely, on any simple base cycle, choosing a path independently in every visited cell produces an expanded simple cycle. The transit assigned to a visited cell counts its path and one joining edge.

For each port pair its possible transits form an integer interval. The triangle has interval [2,3], the two seven-cells have intervals [3,7],[3,7],[4,7] and [3,7],[3,7],[3,7], and the 15-cell has intervals [4,15],[4,15],[6,15]. The singleton has transit 1. The nine retained rooted records and a path enumerator are included under [cells](cells). Every cell has zero internal cycles of the four excluded lengths.

Replacing an all-[3,7] cell by the other seven-cell preserves its order and restricts the possible transits for one port pair, whichever pair is assigned to [4,7]. This preserves avoidance of the four forbidden lengths. It suffices to analyze the remaining three non-singleton signatures and the singleton.

At a fixed base vertex the two ports in use are specified by the omitted incidence. For a 7- or 15-cell choose one marked incidence such that omitting it gives the larger minimum. The other two choices have the same transit interval. The encoding includes all three possibilities. The interval on a whole base cycle is the sum of the visit intervals, because all integer sums between the two endpoint sums are attainable.

## Short 8-cycle cases

The 720 permutations of the six symbols in the pair-and-matching description act by base automorphisms. They map a chosen 8-cycle onto each of the 90 base 8-cycles. Arbitrary port assignments transform with their incidences. The action and coverage are checked by [audit_coverage.py](audit_coverage.py).

Suppose some 8-cycle has minimum transit at most 32 in a valid assignment. Its maximum must be below 32. If the maximum is also below 16 the assignment is represented in the lower window. Otherwise the minimum must be above 16, and it is represented in the upper window. Move this 8-cycle to the fixed representative by an automorphism. The short-window formulas check necessary forbidden-length constraints on 312 and 162 base cycles, respectively. Using a subset of necessary constraints suffices for refutation.

## All 8-cycles long

Here the minimum transit \(L_C\) on every 8-cycle is at least 33. Each local omitted incidence occurs in eight of the 90 base 8-cycles. With \(n_{15},n_7,n_3,n_1\) denoting cell counts, this gives
\[
\sum_{|C|=8} L_C = 8(14n_{15}+10n_7+6n_3+3n_1).
\]
The order budget and the lower bound \(90\cdot 33\) allow at most one singleton, checked by looping over all nonnegative cell counts summing to 30.

For the parity refinement, attach to every edge its 90-bit incidence vector on the base 8-cycles. The 15-cell and triangle always contribute even minima. A 7-cell contributes an odd minimum precisely when its marked edge belongs to the cycle. A singleton contributes an odd minimum exactly when the cycle contains its vertex. The bit vector of odd minima is therefore in the binary span of the edges' incidence vectors, plus the zero offset or the 90-bit visit vector for the single singleton. A 16-row basis gives 65,536 vectors. Enumerating all of them at each allowed offset establishes at least 30 even minima.

Every even minimum is at least 34. Combining the tightened sum lower bound \(90\cdot 33+30\) with the order constraint leaves only \((19,11,0,0)\) and \((20,9,1,0)\). Both have total minimum 3008, which permits at most 38 even minima. With no singleton, the unshifted binary span has 4,086 such masks. They form eleven orbits under the same 720 base automorphisms.

The all-long CNF for a representative parity mask imposes one of the two allowed histograms. If the mask has \(e\) even minima, the minimum on each cycle is at least 33 or 34 according to its parity, and it can exceed this floor only in increments of 2. The total excess above the floors is \(38-e\). The formula constrains every local excess and their sum to these bounds. The eleven refutations close the case where all 8-cycles have minimum above 32.

## Checking the formulas and traces

The Boolean type indicators are \(Q_3,Q_7,Q_{15}\) for cell order at least 3, 7 or 15. A marked incidence is chosen exactly when \(Q_7\) is true. Vertex order is \(1+2(Q_3+2Q_7+4Q_{15})\). If \(m\) indicates the omitted incidence being marked, its minimum transit is
\[
1+Q_3+Q_7+(Q_{15}\lor m)+2(Q_{15}\land m).
\]
The CNF for a selected cycle enforces \(\min>d\) or \(\max<d\) for each relevant forbidden length \(d\).

The totalizers use Boolean thresholds for sums of lists of literals, with repeats representing weights. A parent threshold at \(a+b\) holds whenever the two children have at least \(a,b\) true entries. If the children have at most \(a,b\), the parent threshold at \(a+b+1\) is false. All attainable counts extend the primary assignment to these thresholds, including the truncations used in the implementation. The CNF imposes only the necessary window constraints and proved case restrictions.

[replay.py](replay.py) recomputes the count restrictions, parity orbits and every DIMACS input from the [encoder](encode.py). It verifies hashes and reruns the [independent binary LRAT checker](lrat_rup.cpp), which checks each added clause by reverse unit propagation and requires a final empty clause. The script accepts gzip-compressed LRAT files and uses only Python 3 and a C++17 compiler. CaDiCaL 2.1.2 produced the traces. It is unnecessary for replay.

Run from the certificate directory.

```sh
python3 replay.py
```
