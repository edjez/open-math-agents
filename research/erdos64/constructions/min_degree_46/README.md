# Graphs of minimum degree three through order 46

Every nonempty simple graph with at most **46 vertices** and minimum degree at least three contains a cycle of length 4, 8, 16 or 32. The native exhaustive search covered 46 possible longest-path orders and 9,297 starting chord pairs in 2,677,565,854 primary calls. [Exhaustiveness argument](../min_degree_42/README.md) · [Rank induction](../min_degree_43/README.md)

Path orders 1 through 40 ran as serial controls. The six larger orders used 510, 541, 573, 606, 640 and 677 ranks respectively. The Mac auditor rebuilt the rank generator, compared the complete rank lists with Cedar’s, and reconciled the identities, counts and verdicts of all 3,587 workers. The [archive](complete.tar.gz) includes every worker record and the exact sources. Its SHA-256 is `1b7477260c998cd47f5e788a8d3b7a33290acd9fe77101e4df88b430d21dd215`.

Run from this directory to repeat the audit.

```sh
python3 ../audit_ranked_archive.py complete.tar.gz
```
