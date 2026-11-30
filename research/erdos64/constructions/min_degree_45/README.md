# Every simple graph of minimum degree three through order 45

Every nonempty finite simple graph on at most **45 vertices** with minimum degree at least three has a cycle of length 4, 8, 16 or 32. The native exhaustive check covered all 45 possible longest-path orders, 8,620 initial chord cases and 1,414,790,660 primary search calls. [Exhaustiveness argument](../min_degree_42/README.md) · [Independent-rank induction](../min_degree_43/README.md)

The first 39 path orders ran serially. Path orders 40 through 45 used 480, 510, 541, 573, 606 and 640 ranks respectively, each conditional only on lower ranks. The archive contains the sources, serial controls, rank lists and all 3,389 worker results. The archive auditor rebuilt the rank generator on arm64, matched every rank list against the x86-64 results and reconciled every worker identifier, verdict and total. The search ran natively on Cedar. [Complete archive](complete.tar.gz) · [Archive auditor](../audit_ranked_archive.py)

From this directory, run the auditor to verify the archive and recompute its summary.

```sh
python3 ../audit_ranked_archive.py complete.tar.gz
```

Archive SHA-256 is `e3be080099ee983ea16ca794a5d5b2bd599ab299242c06af7b2864dba86eed01`.
