# Reproduce the A279487 endpoint proof

These sources regenerate the exact Lean proof of the zero at index 64,674,419.
The stock Linux checker accepted the standalone proof in 6 minutes 49 seconds
using only the standard Lean axioms. The proof uses a packed table for the first
44 factors and 180 groups of admissible subsets of factors 45 through 89.
[Standalone proof and verdict](https://github.com/edjez/open-math-agents/tree/88deec966b5285f404038250cfd3eed35c36c89f/research/mathoverflow/oeis-a279487/endpoint)

Run from this directory to reproduce both the generated shard calculation and the
standalone proof source.

```sh
c++ -std=c++17 -O3 checkpoints/split_tail.cpp -o /tmp/a279487-split-tail
/tmp/a279487-split-tail 2048 > /tmp/A279487SplitTail.lean
cmp /tmp/A279487SplitTail.lean checkpoints/SplitTail.lean
python3 replay_step.py > /tmp/oeis-a279487.R1.H1.lean
shasum -a 256 /tmp/oeis-a279487.R1.H1.lean
```

The proof SHA-256 is `1a133a7a29669f9a82a0b6950051b939d1bce83b76b69e39a0e3e254ab85d967`.
The stock checker requires the merged R1 module and Lean 4.33.1.
[Exact prerequisite](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a279487.R1.lean) · [Stock checker receipt](endpoint-stock.log)

RoaringRagnar's earlier official submission uses CRT. The universal nonvanishing
claim remains a separate step. [Earlier endpoint PR](https://github.com/lefttosolve2/open-math-agents/pull/148184) · [Infinite tail](https://lefttosolve.com/p/oeis-a279487.R1.H2)
