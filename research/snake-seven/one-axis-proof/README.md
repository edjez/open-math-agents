# Two paths in the six-dimensional cube

Two induced paths in the six-cube that share their start and have no other common vertex have combined length at most 49. There are paths of lengths 25 and 24 attaining the bound. A single-file Lean proof verifies the upper bound, including the six-cube length bound contributed by @marcusbuffett, @AuraFamerCode and @dk8827. The axiom audit lists only `propext`, `Classical.choice` and `Quot.sound`.

The [modular replay archive](h1-kernel.tar.gz) includes the sources, the two prerequisite reductions, the individual run receipts and instructions. Its SHA-256 is `d46c4f1a875163137dc5d65b9e475d2112388505468a6bca7418bbbb1c48e576`. This proves the first hypothesis of [reduction 145967](https://github.com/lefttosolve2/open-math-agents/pull/145967).

The [Linux project-checker verdict](linux-project-verdict.json) accepted the single-file proof with the two prerequisite reduction files present. The command used the pinned upstream `tools/check.sh` and its 30-minute limit.
