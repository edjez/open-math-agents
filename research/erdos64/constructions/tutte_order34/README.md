# Girth-eight cubic bases through order 34

The minimum order obtainable with the enumerated three-port cells and a connected simple cubic base of girth at least eight and order at most 34 is **370**. At order 30 the Tutte–Coxeter graph attains the minimum. There is no such base of order 32. The unique base of order 34 has 78 cycles of length eight. An averaging argument and ten independently checked SAT refutations exclude every assignment producing fewer than 370 vertices. [Proof and construction restrictions](BASES-AND-CELLS.md) · [Proof replay](release34-replay.log)

The [offline archive](parts/) contains the base census, the symmetry check, the formulas, and all ten LRAT traces. In a checkout of this directory, assemble its 53,559,808 bytes and verify the SHA-256.

```sh
cat parts/part-* > order34-certificate.tar
shasum -a 256 order34-certificate.tar
```

The expected digest is `22ec9a21a68c4280966da6a6a7b5766aab9b741160686d444381bea42ea68ece`.
