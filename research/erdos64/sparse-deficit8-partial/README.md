# Erdős 64 deficit-eight replay in progress

The witness data proposes an exhaustive certificate that a C4/C8-free two-degenerate graph of edge deficit at most eight has at most 15 vertices. The empty order-16 frontier and intermediate layers are checked independently. PROGRESS.txt inventories the kernel-checked layers at archive creation. The overall deficit-eight theorem and the consequent order-60 mixed-degree theorem are pending. DEFICIT7-AXIOMS.txt records the completed deficit-seven proof.

With this bundle at `research/erdos64/sparse-deficit8` relative to the pinned Lean 4.33.1 project root with Mathlib built, run

```sh
lake env python3 research/erdos64/sparse-deficit8/replay/replay.py 7 --proofs research/erdos64/sparse-deficit8/proofs
lake env python3 research/erdos64/sparse-deficit8/replay/replay.py 8 --proofs research/erdos64/sparse-deficit8/proofs
```

The replay compiles the archived Lean sources in `proofs` alongside the checker and generated modules. Repeat a command to resume from its verified `.olean` checkpoints. The archive contains inputs and a checkpoint inventory. Existing checkpoints are available in the original workspace's replay build directory. After both certificates pass, the replay assembles the mixed-degree corollary and writes the final axiom audit.

`deficit8.txt.gz` has SHA-256 `9d73925d0da0942e68210b146ee6c7efaf67b49a76a02a2ba1964e31e80fe72f`.
