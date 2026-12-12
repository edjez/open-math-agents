# Forced 64-cycles on three cubic bases of girth 14

Every expansion of each base below by oriented $H_7$ and $H_{15}$ cells has a 64-cycle. The table gives lower bounds on the number of **distinct base cycles** that lift to a 64-cycle, so it also lower-bounds the number of distinct 64-cycles in the expansion. The first two bases are the graphs of Exoo and Kolokolnikov. The third is Exoo’s earlier 384-vertex graph. [372- and 380-vertex constructions](https://arxiv.org/html/2611.09000v1) · [384-vertex base data](https://houseofgraphs.org/data/cages/k3_g14_n384.g6)

| Base order | Base 14-cycles $m$ | Maximum possible total $A$ below | Guaranteed 64-cycle projections |
|---:|---:|---:|---:|
| 372 | 2,304 | 11,136 | 77 |
| 380 | 2,304 | 11,200 | 64 |
| 384 | 2,832 | 13,536 | 125 |

At each vertex mark the edge attached to the cell’s special port. Let $q(C)$ count the marked edges pointing out of a base 14-cycle $C$, with one possible mark at each vertex. With all $H_{15}$ cells its minimum transit sum is $56+2q(C)$. Replacing an $H_{15}$ by the corresponding $H_7$ lowers the minimum. The maximum sum is at least $14\cdot7=98$, and every integer between the extremes occurs. Consequently $q(C)\le4$ guarantees a 64-cycle, independently of the mixture of cells. This uses the transit-window argument in García’s Lemmas 3.2 and 5.2. [García’s paper](https://arxiv.org/html/2609.04686v1#S5)

Let $c(v,e)$ be the number of base 14-cycles through $v$ that omit its incident edge $e$, and set $A=\sum_v\max_{e\ni v}c(v,e)$. Summing the chosen marks first by vertices gives $\sum_C q(C)\le A$. At most $\lfloor A/5\rfloor$ cycles can have $q(C)\ge5$. Thus at least $m-\lfloor A/5\rfloor$ cycles lift to length 64. A lift projects back to its base cycle, so distinct projections give distinct lifts.

The same argument applies to every finite arc-transitive cubic base of girth 14. The automorphism group acts transitively on the pairs $(v,e)$, so all their omitted-incidence counts agree and $A=14m/3$. At least $\lceil m/15\rceil$ different shortest base cycles then lift to 64-cycles in every $H_7/H_{15}$ expansion.

The standard-library checker reconstructs the two Moore-tree graphs from the authors’ permutation, orbit data and excision. It enumerates paths of length seven from each vertex in each base, pairs paths with common endpoints, and counts every shortest cycle at its least vertex. A separate minimum-root depth-first search gave the same three totals and omitted-incidence budgets. [Replay code](check.py) · [Moore-tree data](moore-data.json)

The reusable incidence bounds are also formalized in Lean 4.33.1. The finite counting lemma accepts arbitrary finite cycle and vertex sets, a chosen port at each vertex, and an incidence allowance uniform over the ports at that vertex. A second theorem derives the ceiling bound for 14-cycles directly from balanced omitted-port frequencies. The graph-specific counts above are supplied by the replay script. [Lean proofs](PortCounting.lean)
