# One possible degree-two vertex through order 38

Every nonempty finite simple graph on at most **38 vertices** with one distinguished vertex of degree at least two and all other vertices of degree at least three contains a cycle of length 4, 8 or 16. The exhaustive native search closed all 38 possible longest-path orders, with 5,010 initial cases and 74,330,142 primary calls. The archive contains the source, compiler details, per-order logs, exact commands and native exit codes. [Proof of exhaustiveness](../marked_paths.md) · [All results](results.json) · [Replay archive](one-38-results.tar.gz)

The kernel-checked projection theorem transfers this native bound to any graph on at most **115 vertices** having an independent set that contains at least half the vertices and whose members have degree at least three. Such a graph contains a cycle of length 4, 8, 16 or 32. In particular this applies to bipartite graphs of minimum degree three through order 115. The cutoff is twice the integer part of (3 × 38 + 1)/2, plus one. [Projection theorem](../../lean/Erdos64ApexShoreBudget.lean)

## Replay

Run from this directory with Bash or Zsh and a C++17 compiler.

```sh
tar -xOf one-38-results.tar.gz source.tar.gz | tar -xz
c++ -std=c++17 -O3 cedar-native-01/marked/verify_marked_paths.cpp -o /tmp/erdos64-one38
/tmp/erdos64-one38 --edge-minimal --ambient 38 {1..38}
```
