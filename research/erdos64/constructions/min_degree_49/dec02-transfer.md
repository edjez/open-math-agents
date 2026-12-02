# Reusing ranks across ambient orders

At fixed longest-path order, the initial endpoint branching and rank ordering use only the labelled path and its chords. In the reviewed engine an ambient-order comparison is reached only in the residual search. The counter `residual_start` advances before the first call from the primary search into that residual search. A successful order-48 rank with zero residual starts and zero residual states therefore proves the same conditional exclusion at order 49. Earlier ranks remain hypotheses at the larger ambient order. Only a consecutive prefix can be applied unconditionally.

The order-48 and order-49 drivers differ only in their input cap guard and the size of their graph key. Both key widths accommodate every labelled edge on the paths being transferred. The order-49 driver adds a compile-time capacity check. The engine source is byte-identical, and the verifier compares the entire ordered list of initial chord pairs independently at each shared path order. It also compares every search counter when the two computations overlap.

The complete order-48 archive supplies 2,304 such ranks for longest-path orders 44–48. At the first December 2 checkpoint Cedar had produced 410 native receipts. Of those, 131 independently matched a transferable rank. The union covers 2,583 of 4,217 jobs and leaves 1,634 pending. The [frontier](dec02-first-combined.json) gives the six per-order prefix lengths and every pending ID. This count describes evidence from both sources. The direct-run count is retained separately.

From this directory, replay both input audits and recover the exact frontier with the following command.

```sh
python3 transfer_ranks.py ../min_degree_48/complete.tar.gz resume-dec02-first.tar.gz /tmp/erdos64-49-combined.json
```

Both Mac and Cedar independently audited the [December 2 archive](resume-dec02-first.tar.gz). Its SHA-256 is `772408ee57c329adf0fdee4feac5837a0b57afb7625814bdf068811b271fc19d`. The binaries match the previously published checkpoint. The sealer retains that original compiler record and records the new Linux runtime separately.
