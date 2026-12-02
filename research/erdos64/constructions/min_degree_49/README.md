# Sealed checkpoint for the order-49 census

The order-49 search has ruled out a dyadic-cycle-free graph of minimum degree at least three in every case with longest-path order at most 43. At cutoff, 374 of 4,217 scheduled jobs had successful receipts. Path orders 44–49 are still open. The separate order-48 census is complete. [Order-48 result](../min_degree_48/README.md)

| Longest-path order | Ranked jobs | Checked receipts | Admitted prefix |
| --- | ---: | ---: | ---: |
| 44 | 606 | 59 | 59 |
| 45 | 640 | 60 | 60 |
| 46 | 677 | 58 | 58 |
| 47 | 713 | 57 | 44 |
| 48 | 750 | 50 | 8 |
| 49 | 788 | 47 | 13 |

Each receipt uses the preceding ranks as hypotheses. A checked receipt past the first gap becomes admissible once every preceding rank has closed. The archive records the 3,843 pending job IDs, including 30 suspended in flight. It preserves the original receipts, native source and binaries, build manifest and rank schedule. The independent Mac audit regenerated the rank lists and checked identities and counters for every saved receipt. It tallied 7,705 starting pairs and 6,659,441,004 primary search calls. [Rank induction](../min_degree_43/README.md) · [Audit output](final-mac-audit.json)

Run these commands in this directory to verify the sealed archive and reproduce the audit.

```sh
shasum -a 256 -c resume-final.tar.gz.sha256
python3 seal_snapshot.py audit resume-final.tar.gz
```

The audit rebuilds the rank generator and validates the saved search records. The artifact records completed searches and the exact frontier for continuation. [Archive](resume-final.tar.gz) · [SHA-256](resume-final.tar.gz.sha256)
