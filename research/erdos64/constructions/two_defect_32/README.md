# Two exceptional vertices through order 32

Every finite simple graph on 3 to **32 vertices** with minimum degree two and at most two vertices of degree two has a cycle of length 4, 8 or 16. The exhaustive native census covers all 32 longest-path orders. It made 326,208,706 primary calls, started 1,269,662 residual searches and visited 2,889,944 residual states. Every native run returned zero. The source hashes, exit codes, commands, binary identity and archived log digests were checked on a second machine. [Per-order results](summary.json) · [Full replay archive](two-32-results.tar.gz) · [Proof of exhaustiveness](../two_defect_paths.md) · [One-defect input](../marked_38/README.md)

In particular, a finite simple graph of minimum degree three which becomes bipartite after deleting one vertex has a cycle of length 4, 8, 16 or 32 through **98 vertices**. The general projection constructs an auxiliary graph with up to two degree-two vertices whose cycles double in the original graph. At a host order of 98, its order is bounded by the integer part of (2 × 48 + 2)/3, which is 32. The projection and pruning lemmas are checked in Lean. The new finite input is checked by the native program. [Projection](../../lean/Erdos64ApexProjection.lean) · [Pruning](../../lean/Erdos64TwoCore.lean)

The same finite input and the one-defect result through order 38 extend the distant-separator bounds. For a two-vertex cut with separator vertices at distance at least nine the new host cutoff is **70**. For a two-edge cut with distinct endpoints on each side the new cutoffs are **71** at side distances at least eight and **72** at side distances at least nine. These are the general bounds K+L, K+L+1 and K+L+2 evaluated at K=32 and L=38. [Separator hypotheses and proof](../distant_separators.md) · [Farther edge cut](../../lean/Erdos64TerminalProbe.lean)

To run the original native census from this directory in Bash or Zsh:

```sh
shasum -a 256 -c two-32-results.sha256
tar -xOf two-32-results.tar.gz source.tar.gz | tar -xz
c++ -std=c++17 -O3 cedar-native-01/marked/verify_two_defect_paths.cpp -o /tmp/erdos64-two32
/tmp/erdos64-two32 32
```
