# Minimum expansion order in the two one-switch neighborhoods

The minimum is **370** among five-cell expansions of connected simple cubic bases obtained by one 2-edge switch from either rank 276 or rank 280 of the order-30 girth-seven-or-higher census. A 2-edge switch deletes two vertex-disjoint edges and inserts a different perfect matching on their four endpoints. The forbidden cycle lengths are 4, 8, 16, and 32. All port assignments are included.

The upper bound is attained inside the switch family itself. In the zero-based labelling of rank 276, delete edges `20–25` and `26–27` and insert `20–26` and `25–27`. The result is isomorphic to rank 280, the Tutte–Coxeter graph, whose 370-vertex expansion was verified previously. [Explicit switch isomorphism and witness check](verify_upper.py) · [Upper-bound replay](upper-bound.log) · [Original census](../cubic_bases_30/README.md)

## Enumeration

Each starting graph gives 1,620 legal labelled switches. Canonical labelling by nauty 2.8.9 gives 104 isomorphism classes from rank 276 and five from rank 280, with three classes common to both. The 106 distinct outputs have this distribution.

| Base girth | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|
| Classes | 26 | 31 | 27 | 17 | 4 | 1 |

Five are earlier census ranks 118, 273, 276, 280, and 350. The other 101 classes are new relative to that census. In the catalogue, each operation `[rank,a,b,x,y]` removes `ab,xy` and inserts `ax,by`. Graph6 records are canonical, ordered lexicographically, and indexed from zero. [Class catalogue](classes.json) · [Enumerator](enumerate_switches.py)

## Lower bound

Each base vertex is replaced by a three-port cell of order 1, 3, 7, 7, or 15. A transversal of a simple base cycle visits distinct cells, so all integer lengths between the sum of the minimum transit lengths and the sum of the cell orders occur. The symmetric seven-cell has minimum 3 at all port pairs. Choosing any marked pair in the asymmetric seven-cell raises one minimum from 3 to 4 and leaves the order and the other minima unchanged. Every avoiding design therefore satisfies the necessary cycle inequalities of an assignment using the asymmetric seven-cell in place of any symmetric one. The eight choices per vertex are the two small cells and the three special-port placements for each of the asymmetric seven-cell and fifteen-cell. [Five-cell profiles](../cubic_bases_30/README.md)

All 101 new graphs have an OR-Tools 9.15.6755 CP-SAT infeasibility receipt under the order budget of 369. On 100 of them the initial model containing all simple base cycles through length 10 was already infeasible. On class 98, an initial candidate admitted 13,315 forbidden windows among 34,913 simple base cycles. Adding 150 of those cycles made the enlarged model infeasible. The remaining five graphs inherit their earlier lower bounds. [Original solver archive](../cubic_bases_30/erdos64-cubic-bases-30.tar.gz) · [Receipt archive](receipts.tar.gz) · [Receipt audit](verify_switches.py)

## Proof certificates

Each of the 101 new bases has an independently checked binary LRAT refutation. For 91 of them, the cycle constraints through length 10 are inconsistent even when the order budget is removed. Class 98 has the same unrestricted exclusion using base cycles through length 11. The other nine refutations use the order cap of 369. Thus **92 of the 101 new bases admit no avoiding expansion of any order**. The four shards for these bases contain 3,356,799 retained RUP steps. [Class and shard hashes](certificates/manifest.json) · [Classes 0–26](certificates/proofs-000-026.tar) · [Classes 27–52](certificates/proofs-027-052.tar) · [Classes 53–78](certificates/proofs-053-078.tar) · [Classes 79–105](certificates/proofs-079-105.tar)

The supplemental shard covers the three inherited ranks 118, 273, and 350. For integer cycle weights $w_C$ and positive integer scale $s$, put $m_v=\min_t(sq(t)-\sum_{C\ni v}w_C\ell_{v,C}(t))$, where $q(t)$ is the order of a local choice and $\ell_{v,C}(t)$ is its minimum transit. If every supported cycle has minimum length at least 33, the total order is at least $(33\sum_C w_C+\sum_v m_v)/s$. A bound above 369 forces at least one supported cycle to have minimum at most 32. Avoiding 32 then forces that cycle’s upper endpoint below 32. The verifier checks this integer bound before adding the corresponding disjunction to any CNF that uses it. [Integer bound checker](dual_bound.py) · [Supplemental refutations](certificates/proofs-legacy.tar)

The integer all-long bounds are 376 on rank 118 (35 supported cycles), 375 on rank 273 (23 cycles), and 791/2 on rank 350 (30 cycles). The 104 trimmed traces together verify 3,773,814 RUP additions.

The full 106-class lower bound uses the 104 refutations here together with the earlier trace-backed results for ranks 276 and 280. [Rank-276 certificate](../cubic_bases_30/README.md) · [Rank-280 certificate](../tutte_370_optimality/OPTIMALITY.md)

## Independent Boolean encoding

The independent encoder uses three nested Boolean thresholds for the order of each cell and a marked incident port for the larger cells. For a given cycle, it constructs a Boolean decision diagram for a sum reaching a specified threshold. Each decision node is encoded by the equivalence between its Boolean variable and its if-then-else expression. For each forbidden integer $d$, the constraint is $L\ge d+1$ or $U<d$, where $L$ is the sum of the minimum transit lengths and $U$ is the sum of the cell orders. The budget, when used, is encoded by the same construction. The binary LRAT checker verifies positive-hint reverse unit propagation through the empty clause. [Encoder](certify.py) · [Original independent checker](../tutte_370_optimality/lrat_rup.cpp) · [Dependency trimmer](trim_lrat.cpp)

Run the replay from the directory containing this README with Python 3.9 or later and a C++17 compiler. The first command extracts the required census files from the adjacent published archive.

```sh
tar -xf ../cubic_bases_30/erdos64-cubic-bases-30.tar.gz -C ../cubic_bases_30 --strip-components=1 erdos64-cubic-bases-30/cubic-generators/g7-30.g6 erdos64-cubic-bases-30/f5-base.py erdos64-cubic-bases-30/short-cycle-cells.py erdos64-cubic-bases-30/lrat_rup.cpp erdos64-cubic-bases-30/tutte_370.py erdos64-cubic-bases-30/tutte_370.g6 erdos64-cubic-bases-30/verify.py erdos64-cubic-bases-30/requirements.txt
c++ -O2 -std=c++17 ../cubic_bases_30/lrat_rup.cpp -o /tmp/erdos64-switch-lrat-check
python3 verify_switches.py --checker /tmp/erdos64-switch-lrat-check
python3 verify_upper.py
```

Pass the installed nauty 2.8.9 `labelg` executable with the optional `--labelg` argument to regenerate the switch catalogue. The native search driver accepts `--workers` and `--out` and uses the versions in the original census requirements. [Native search driver](solve_switches.py) · [Pinned packages in the solver archive](../cubic_bases_30/erdos64-cubic-bases-30.tar.gz)
