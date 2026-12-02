# Compact branch checking for Erdős 64

The five-bit stream records which vertex needs an additional neighbor.
The Lean checker reconstructs exclusions and checks every closed branch
using a cycle, a short path between the marks, or a degree obstruction.

Lean certifies the checker and all marked distances 12 through 19 for
connected two-defect critical models on at most 20 vertices. In particular,
the graph theorem is `Erdos64CompactBranch.no_long_model_order20`.
The axiom audits list propext, Classical.choice, and Quot.sound.

The C++ emitter generated streams for distances 2 through 11 externally.
Those shorter distances are outside this kernel-certified release. The
complete order-20 proof and the bounded apex step remain open in this
compact format. The tool does not use the extra 30-edge cutoff.

## Replay

Extract the archive and run `replay.py` with `--project` pointing to a
built Formal Conjectures checkout and `--lean-bin` pointing to the pinned
Lean toolchain's bin directory. The exact revisions are in `VERSIONS.json`.
The script checks SHA-256 digests before compiling all six Lean sources.
It builds its own temporary objects and needs no existing proof cache.

The generator is optional for replay. After compiling
`generation/compact_branch_schedule.cpp` with a C++17 compiler, call the
executable with the graph order and marked distance. Its output can be
packed using `generation/pack_compact_branch_schedule.py`.
