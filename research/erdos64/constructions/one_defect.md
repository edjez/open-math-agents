# A bounded-order check for cubic bipartite graphs

Every nonempty finite simple cubic bipartite graph on at most 104 vertices has a cycle of length 4, 8, 16 or 32. The computation checks connected simple graphs without cycles of length 4, 8 or 16 in two families. The first family has one vertex of degree two and all other vertices of degree three, with order at most 33. The second family is cubic, with order at most 34. Neither family contains a graph avoiding all three lengths.

## Parity projection

Let the two sides of a cubic bipartite graph \(G\) of order \(N\) be \(L\) and \(R\). Counting edges gives \(|L|=|R|=N/2\). The map \(\sigma:\mathbb F_2^L\to\mathbb F_2^R\) sends a set \(S\subseteq L\) to the set of right vertices with an odd number of neighbors in \(S\). It is linear.

- If the kernel contains a nonempty \(S\), each right vertex has zero or two neighbors in \(S\). Replace each right vertex with two such neighbors by an edge between them. The resulting graph on \(s=|S|\) vertices is cubic and satisfies \(3s\le N\). The sum of degrees is \(3s\), so \(s\) is even.
- If the kernel is trivial, \(\sigma\) is bijective. Take the preimage \(S\) of any singleton \(\{r\}\). Remove one incidence from \(r\) into \(S\) and use the same projection. The resulting graph has one degree-two vertex and all other vertices cubic. Before removing the incidence, \(r\) contributes at most three and each other right vertex contributes at most two, so \(3s\le N+1\). The sum of degrees after projection is \(3s-1\), so \(s\) is odd.

A parallel pair gives a four-cycle in \(G\). In a simple projection each edge has its own right vertex as a supplier, so every simple cycle lifts to a simple cycle of twice its length. Each connected component is cubic or has just one degree-two vertex. If the census reaches order \(2k\) for cubic graphs and \(2k-1\) for graphs with one degree-two vertex, it covers \(N\le 6k\) because \(s\) is odd in the singleton case. The primary computation gives \(k=17\). The independent verifier reaches \(k=16\).

## The boundary order

At \(N=6k+2\), the kernel projection still has order at most \(2k\). The only singleton projections too large for the census have order \(2k+1\). Suppose every singleton preimage \(S_r\) has that order. Then \(3|S_r|=N+1\), so every right vertex other than \(r\) has exactly two neighbors in \(S_r\) and \(r\) has three. The complement \(T_r=L\setminus S_r\) has \(k\) vertices and contains exactly one neighbor of each right vertex other than \(r\). The following construction uses two such covers. [Order-74 argument](order74.md)

Choose distinct \(r,t\in R\) and put \(A=T_r\setminus T_t\), \(B=T_t\setminus T_r\). They have equal size at most \(k\). Each \(q\in R\setminus\{r,t\}\) has one neighbor in each cover. When these two neighbors differ, place their edge in a bipartite graph \(F\) on \(A,B\). The neighbors must lie in the two respective set differences since any neighbor in the intersection would be chosen by both covers. A parallel pair in \(F\) gives a four-cycle in \(G\), and cycles in \(F\) lift to twice their lengths.

Every incidence at a vertex in \(A\) supplies an edge of \(F\), except for the incidence at the unique neighbor \(a\) of \(t\) in \(T_r\). This vertex lies in \(A\) because \(T_t\) misses \(t\). Symmetrically, there is exactly one missing incidence in \(B\). Thus \(F\) has one degree-two vertex on each side and all other vertices cubic.

Apply the parity map from \(A\) to \(B\). A nonempty kernel set projects to a cubic graph or a graph with one degree-two vertex, according to whether it contains \(a\). If the map is bijective, use a singleton preimage that omits \(a\). Such a preimage exists because the preimages of the two singleton neighbors of \(a\) differ by \(\{a\}\). Remove one incidence into the singleton as before to obtain one degree-two vertex. The order \(s\) of the second projection satisfies \(3s-1\le 2|B|\) in the kernel case and \(3s\le 2|B|+1\) in the singleton case. Therefore \(s\le\lfloor(2k+1)/3\rfloor\).

A parallel pair in the second projection gives a four-cycle in \(F\) and an eight-cycle in \(G\). Otherwise, the census on a connected component gives a cycle of length 4 or 8 whenever \(\lfloor(2k+1)/3\rfloor<16\). It lifts twice to length 16 or 32 in \(G\). At \(N=104\) the second projection has order at most 11.

## Reproducing the census

The two implementations start at a distinguished vertex. In the cubic case any vertex can be distinguished. All labels except label zero are assigned when a vertex is first reached. At each step, the current vertex needs some number of additional neighbors. A completion specifies which discovered vertices fill some of those places. All remaining places can receive consecutive fresh labels by relabeling the undiscovered vertices. The discovered graph stays connected. In any connected completion, some discovered vertex still has a missing incidence while undiscovered vertices remain.

The first implementation processes labels in order and checks each proposed old edge for a simple path of length 3, 7 or 15 with the same endpoints. The verifier finishes a vertex of highest current degree, ties going to the smallest label. It chooses a whole set of extra neighbors before adding edges. Any new cycle uses the current vertex and two of its neighbors with at least one new edge. A fresh neighbor cannot lie on the cycle because it has degree one. A pair of old neighbors yields a forbidden cycle exactly when there is a simple path of length 2, 6 or 14 between them in the old partial graph with the current vertex omitted. The verifier collects the endpoints of all such paths from each relevant starting neighbor and checks all pairs involving a new neighbor.

```sh
clang++ -std=c++17 -O3 one_defect.cpp -o ./erdos64-one-defect
./erdos64-one-defect 29 2
./erdos64-one-defect 30 3
./erdos64-one-defect 33 2
./erdos64-one-defect 34 3
clang++ -std=c++17 -O3 verify_one_defect.cpp -o ./erdos64-verify-one-defect
./erdos64-verify-one-defect 29 2
./erdos64-verify-one-defect 30 3
./erdos64-verify-one-defect 31 2
./erdos64-verify-one-defect 32 3
```

For both programs, exit status 0 means that the search exhausted its branches without a completed graph. Status 1 accompanies a completed witness, and status 2 indicates invalid arguments. All runs in the table exited with status 0.

| Order cap | Distinguished degree | States in the independent verifier |
| ---: | ---: | ---: |
| 29 | 2 | 20,604,143 |
| 30 | 3 | 34,321,442 |
| 31 | 2 | 65,055,021 |
| 32 | 3 | 112,030,521 |

The sequential-label search reached cap 33 for one degree-two vertex after 189,782,020 states and cap 34 for cubic graphs after 293,054,142 states. Both exited with status 0. These two additional runs extend the bound from 98 to 104 vertices. The independent neighborhood search above gives a separate verification through 98.

Ripatti's 2017 conference abstract reports order 78 as the smallest cubic graph avoiding 4, 8 and 16. Using that reported census, join the two degree-two vertices in two disjoint copies of a graph by a bridge. This gives a cubic graph with the same cycle lengths and twice the order. The reported census then supplies the hypotheses for \(k=19\), giving order 116 by the same projection argument. [Ripatti, p. 118](https://isem.irk.ru/conferences/mopt2017/en/Abstracts_baikal2017.pdf)

Ducoffe and Dumitru verify the conjecture for every cubic graph through order 48 and every bipartite graph of minimum degree at least three through order 66. Their cubic census and the bridge construction supply the hypotheses for \(k=12\), giving order 74. Every graph needed for those hypotheses has order at most 24 before any bridge is added, so lengths 4, 8 and 16 are the only possible dyadic lengths. [Ducoffe and Dumitru, Theorem 5.1](https://arxiv.org/html/2609.28594v1#S5)
