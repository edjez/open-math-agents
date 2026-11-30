# The unrestricted finite check through 43 vertices

Every nonempty finite simple graph on at most **43 vertices** with minimum degree at least three contains a cycle of length 4, 8, 16 or 32. This is an exhaustive native computation. It covers **7,374 initial cases and 412,041,071 primary search calls**. [Per-order totals](results.json) · [Search and minimality argument](../min_degree_42/README.md)

Choose a counterexample of minimum order and then minimum edge count. Its longest path has one of the orders 1 through 43. Path order 1 was checked on arm64. Path orders 2 through 41 were checked on the x86-64 worker using the same portable fast source as the earlier finite check. Each record contains its native exit code, verdict and log digest. [Order 1](path01.log) · [Orders 2 through 41, with sources and logs](general-43-results.tar.gz)

For path orders 42 and 43, the possible initial pairs of chords are sorted in the same deterministic order as in the serial executable. A worker checking pair j may reuse only pairs with a strictly smaller rank. The result for each pair is therefore conditional on all smaller pairs being impossible. Once all ranks are accounted for, induction proves the entire order. There are 541 ranks at path order 42 and 573 at path order 43. Every rank had native exit zero, a unique chord pair and the expected sorted position. The path-42 workers made 98,118,755 primary calls and the path-43 workers made 185,292,598. [Complete rank records, source and controls](ranked-complete.tar.gz)

Three controls matched the monolithic search exactly on initial pairs, primary calls, expansions, relabelings, residual roots, residual states and longer-path prunes. They used (ambient order, path order) equal to (25,20), (30,25) and (43,27). The complete rank archive SHA-256 is `190c99df27f649009c257933268ad39fb1551c1779c2bdb8730db6c53239fa63`.

## Independent serial replay

Run from this directory with Bash or Zsh and a C++17 compiler. This recomputes the full finite check with the original serial implementation.

```sh
tar -xOf general-43-results.tar.gz source.tar.gz | tar -xz
c++ -std=c++17 -O3 cedar-native-01/general/verify_min_degree_paths.cpp -o /tmp/erdos64-general43
env ERDOS64_TEST_REBASE_FUEL=0 /tmp/erdos64-general43 --also-32 --ambient 43 {1..43}
```
