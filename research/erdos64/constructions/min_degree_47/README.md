# Graphs of minimum degree three through order 47

Every nonempty simple graph on at most **47 vertices** with minimum degree at least three contains a cycle of length 4, 8, 16 or 32. The exhaustive native search handled all 47 possible longest-path orders and 10,010 starting chord pairs in 5,183,499,476 primary calls. [Exhaustiveness argument](../min_degree_42/README.md) · [Rank induction](../min_degree_43/README.md)

Path orders 1 through 41 ran as serial controls. Order 41 had 510 starting pairs. The six larger orders used 541, 573, 606, 640, 677 and 713 ranks respectively. A separate Mac audit rebuilt the rank generator and checked the full case lists, counts and verdicts across 3,791 records. The [archive](complete.tar.gz) includes the worker records and sources. Its SHA-256 is `36303e2b88d6064ad246522e17c35751a38356cec20469c60c571e255b6a10e3`.

Run from this directory to repeat the audit.

```sh
python3 ../audit_ranked_archive.py complete.tar.gz
```
