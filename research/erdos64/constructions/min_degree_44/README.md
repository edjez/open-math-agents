# Every simple graph of minimum degree three through order 44

Every nonempty finite simple graph on at most **44 vertices** with minimum degree at least three has a cycle of length 4, 8, 16 or 32. The native exhaustive check covered all 44 possible longest-path orders, 7,980 initial chord cases and 765,156,813 primary search calls. [Exhaustiveness argument](../min_degree_42/README.md) · [Independent-rank induction](../min_degree_43/README.md)

The first 38 path orders ran serially. The other six used 451, 480, 510, 541, 573 and 606 ranks respectively, each conditional only on lower ranks. The archive includes the sources, serial controls, full rank lists and all 3,199 worker results. An independent program rebuilt the rank generator on arm64, compared all rank listings with the x86-64 results and reconciled every worker identifier, verdict and total. The search itself was run natively. [Complete archive](complete.tar.gz) · [Archive auditor](../audit_ranked_archive.py)

Run from this directory to verify the archive and recompute its summary.

```sh
python3 ../audit_ranked_archive.py complete.tar.gz
```

Archive SHA-256 is `5d5bfdef78fab4a9d830cee4172b382a185b3faf1ff396c9c703f0d041d521c2`.
