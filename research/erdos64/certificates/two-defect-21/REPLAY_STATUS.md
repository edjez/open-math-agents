# Replay update for the provisional order-21 certificate

On 30 November 2026 at 06:57 UTC, Lean had accepted 16 of the 19 distance roots, covering distances 5 through 20. The original source archive records the 15 roots completed when it was prepared. All 194 generated distance-five source files match the corresponding SHA-256 digests in its source manifest.

Lean 4.33.1 reported the following dependencies for the new root.

```text
'Erdos64TwoDefectChecker.Distance5.closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos64TwoDefectChecker.Distance5.seed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Distances 2, 3, and 4 and the final combined theorem were still pending at this checkpoint.
