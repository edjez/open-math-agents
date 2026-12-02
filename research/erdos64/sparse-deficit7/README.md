# Erdős 64 deficit-seven certificate

Lean verifies that a two-degenerate graph with no 4- or 8-cycle has at most 13 vertices when its edge deficit is at most seven. Equivalently, such a graph with at least 14 vertices satisfies e + 8 ≤ 2v.

For an Erdős 64 counterexample minimized by order and then size, let ℓ be its cubic vertex count, h its number of high vertices, and X the sum of the excess degrees above four. Lean verifies ℓ ≥ 2h + X + 10 for order at least 56 when some cubic vertex has only cubic neighbors. The proof uses the smaller-graph hypothesis of a globally minimum counterexample.

## Replay

Use the research branch's Lean 4.33.1 project with its matching Mathlib cache. The bundle has two folders. The `proofs` folder holds the archived Lean dependencies, including the checked deficit-six census and the packed high-vertex projection. The `replay` folder holds the new checker, witness data, generator, and final theorem. The replay copies the archived Lean dependencies into a common build directory and compiles them in import order.

With this bundle at `research/erdos64/sparse-deficit7` relative to the root of that Lean project, run

```sh
lake env python3 research/erdos64/sparse-deficit7/replay/replay.py 7 --proofs research/erdos64/sparse-deficit7/proofs
```

Use the same command to resume. Generated Lean files, per-module logs, and successful build products live under `replay/.build`. The build checks every transition with `decide +kernel`; `AXIOMS.txt` records the final report. `deficit7.txt.gz` has SHA-256 `831f93d891013d741c96d66f75596aecf352ba18ed6ed11b16bcae7d2894c691`.

The deficit-eight witness replay is tracked separately.
