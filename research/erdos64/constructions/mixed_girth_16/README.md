# Two-sided bounds on the Poláček base

There is a connected cubic graph on **8,602 vertices** with no cycles of lengths 4, 8, 16, 32 or 64, and with a cycle of length 128. This improves our previous 8,658-vertex witness for García’s $f(6)$. On this particular base, any construction using the two cells $H_7$ and $H_{15}$ that avoids those lengths must have **at least 8,074 vertices**. The upper bound applies to $f(6)$ itself. The lower bound applies to this family of expansions. [García’s window lemma and published upper bound](https://arxiv.org/html/2609.04686v1) · [Poláček’s cubic base graph](https://houseofgraphs.org/data/cages/k3_g16_n702.g6)

## Upper bound

Replace 241 of the 702 base vertices by $H_7$ and 461 by $H_{15}$. At each vertex the certificate specifies the cell and the distinguished incident edge. The three half-edge weights of $H_7$ are $(1,2,2)$ and those of $H_{15}$ are $(1,3,3)$, with weight 1 on the distinguished edge. For each of the three pairs of ports, the minimum length of a transit through the cell, including one joining edge, is the sum of the two half-edge weights. Every length up to the order of the cell is attained. The verifier enumerates the paths and the internal cycles directly. [Cell and weighted-girth verifier](../verify.py) · [Complete assignment](record.ports)

A cycle traversing several cells projects to a simple base cycle because it uses exactly two of the three joining edges at every cell it visits. Give each base edge the sum of its endpoint weights. Deleting each base edge in turn and finding the shortest alternate path gives minimum crossing length 65. The verification also exhibits a base cycle whose transit interval contains 128. [Verification log](replay.log)

## Lower bound

Select 4,212 of the 9,828 simple 16-cycles of the base by the incidence rule implemented in the certificate. Each base vertex occurs exactly 32 times for each choice of **omitted port**, the incident edge outside the cycle. Over its three omitted ports, $H_7$ contributes minimum transit lengths 3, 3 and 4, summing to 10. For $H_{15}$ they are 4, 4 and 6, summing to 14. Therefore if $H$ vertices carry $H_{15}$, the sum of minimum transit lengths over the selected cycles is exactly $32(7020+4H)$. Every individual minimum must be at least 65, since the maximum possible transit length is at least $16\cdot7>64$ and all intermediate lengths occur.

Parity strengthens the count. At 2,808 pairs of opposite vertices the selected cycles use all three pairs of paths from a set of three paths of length eight with common endpoints. The three paths have integer total weights. Two of them have the same parity, so at least one of their three cycles has even minimum length and hence minimum at least 66. Each selected cycle belongs to exactly two of these triples. Consequently at least $2,808/2=1,404$ selected cycles have even minimum length. Thus
$$
32(7020+4H)\ \ge\ 65\cdot4212+1404.
$$
This gives $H\ge395$ and expanded order $7\cdot702+8H\ge8074$. The cycle, incidence, path and multiplicity counts are all rebuilt from the original graph file. [Cycle certificate](cycle_weights.py) · [Selection weights](weighted-cover.json)

An independent Python implementation starts from the graph6 data and lists the length-eight paths meeting at each pair of opposite vertices. It reconstructs every shortest cycle at all eight antipodes. It obtains the same 4,212 cycles by retaining cycles with an even number of vertices whose omitted incidence occurs 72 times in the full set of shortest cycles. The two implementations give the same bound. [Independent audit](audit_lower_bound.py)

## Replay

From this directory, run `python3 replay.py` with a C++17 compiler available as `c++`. Checking both bounds uses only that compiler and Python’s standard library. The optional search program uses NumPy and OR-Tools to change cell assignments within neighborhoods of the base. [Replay](replay.py) · [Search](neighborhood.py)
