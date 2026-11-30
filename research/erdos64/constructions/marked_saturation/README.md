# Two degree defects through order 21

A graph through order 21 with minimum degree two and at most one vertex below degree three contains a cycle of length 4, 8, or 16. For a two-defect counterexample, the nonneighbors of either mark, excluding the mark itself, must be precisely the endpoints of simple paths from that mark of lengths 3, 7, or 15. Adding an incident nonedge repairs the mark, so a cycle in the repaired graph supplies the required path. An existing edge would close such a path into a forbidden cycle. [Reusable Lean theorem](../../lean/Erdos64MarkedSaturation.lean)

The 8,304-byte reduction splits the two-defect claim into the one-defect theorem (H1) and the remaining two-defect case with this exact neighborhood condition (H2). The reduction becomes eligible after the bounded-apex reduction `Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1` merges. The prerequisite PR was open on November 30, 2026 UTC. [Reduction source](reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.lean) · [Prerequisite PR #139813](https://github.com/lefttosolve2/open-math-agents/pull/139813) · [Local checker verdict](verdicts/reduction.json)

The 420,530-byte H1 proof becomes eligible after the marked-neighborhood reduction `Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1` merges. [Standalone H1 proof](proofs/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean) · [Local checker verdict](verdicts/one_defect.json)

Both files passed the official local checker against their staged parents. The axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. H2 remains open in this reduction.
