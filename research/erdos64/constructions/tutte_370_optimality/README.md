# Optimality of the 370-vertex construction for a fixed cell library

On the Tutte–Coxeter base, 370 is the least order obtainable from the singleton and four enumerated three-port cells while excluding cycles of lengths 4, 8, 16 and 32. The lower bound includes every assignment of cells and ports. [Combinatorial proof](OPTIMALITY.md) · [Independent replay log](release-replay.log)

The [offline certificate archive](parts/) is stored in 25 ordered parts. It contains thirteen compressed LRAT refutations. The checker regenerates the formulas, verifies coverage and replays 7,926,692 proof steps. Its scope is this base graph and cell library.

Run from this directory in a checkout to assemble the 204,829,696-byte archive and verify it.

```sh
cat parts/part-* > tutte-370-certificate.tar
shasum -a 256 tutte-370-certificate.tar
```

The expected SHA-256 is `0ccd19c5b5401b8c32378f604a2d9ec78b65d94ac380b70029b26472e904b`.
