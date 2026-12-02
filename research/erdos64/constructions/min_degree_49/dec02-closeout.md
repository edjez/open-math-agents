# Order-49 census at the December 2 cutoff

All 606 chord ranks at longest-path order 44 are now accounted for. Together with the serial cases this closes longest-path orders 1 through 44 at ambient order 49. A smallest counterexample on 49 vertices would therefore need a longest path on at least 45 vertices. The unrestricted finite bound remains 48 vertices.

The [combined audit](dec02-closeout-combined.json) accounts for 2,764 of 4,217 jobs, leaving 1,453. The primary controller produced 524 direct receipts. The Cedar and Mac supplements bring the distinct direct count to 647. There are 2,304 [transferable order-48 ranks](dec02-transfer.md), including 187 whose counters were reproduced by a direct order-49 run. Ranks after the first gap in each path order continue to depend on all earlier ranks in that order. The audit lists both the exact pending IDs and the admitted prefixes.

| Longest-path order | Covered ranks | Total | Admitted prefix |
| ---: | ---: | ---: | ---: |
| 44 | 606 | 606 | 606 |
| 45 | 487 | 640 | 92 |
| 46 | 510 | 677 | 103 |
| 47 | 524 | 713 | 124 |
| 48 | 532 | 750 | 8 |
| 49 | 62 | 788 | 13 |

The Mac and Cedar independently agreed on the primary checkpoint. The supplementary receipts carry their producing binary identity. The Mac build reproduced three Cedar controls byte for byte, and every independently duplicated rank matched all its counters. The combined report was read back from Cedar before the dedicated session stopped.

| Artifact | SHA-256 |
| --- | --- |
| [Primary resume checkpoint](resume-dec02-closeout.tar.gz) | `c595a30f91b782a6d96204c9c61987e3f80234de38f3e151b5e27256217f7259` |
| [Supplemental Cedar receipts](focus44-closeout.tar.gz) | `567ca84636dd894d4925e1b38d64974fb621b018736b8901d5c4d7755849ad42` |
| [Mac build and receipts](dec02-mac44.tar.gz) | `e5aa746fbb755e2b757c8acd4e02a9132f4ee2fa9d0a12a52d1325cc5b3d4596` |
| [Combined report](dec02-closeout-combined.json) | `74cb47ff9a6c9d770cc889d46206febfe56978b5c5becdf3e935dd89ef39b781` |

Run from this directory to reproduce the combined audit.

```sh
mkdir -p /tmp/erdos64-dec02-replay
tar -xzf focus44-closeout.tar.gz -C /tmp/erdos64-dec02-replay
tar -xzf dec02-mac44.tar.gz -C /tmp/erdos64-dec02-replay
python3 transfer_ranks.py ../min_degree_48/complete.tar.gz resume-dec02-closeout.tar.gz /tmp/erdos64-dec02-replay/combined.json --extra /tmp/erdos64-dec02-replay/focus44 --extra /tmp/erdos64-dec02-replay/focus44-tail --extra /tmp/erdos64-dec02-replay/focus44-final --extra /tmp/erdos64-dec02-replay/dec02-mac44
cmp dec02-closeout-combined.json /tmp/erdos64-dec02-replay/combined.json
```

For a continuation, restore the primary checkpoint using its included sealer and use the combined report's 1,453 pending IDs for new work. The original unfiltered resume controller considers only its own receipts. Durable Cedar storage for this session is `/output/erdos64-cap-49-dec02`.
