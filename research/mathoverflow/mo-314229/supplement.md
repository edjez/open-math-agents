# Square tilings by nine and ten oblongs

With no upper bound on indices or square side, there are exactly 118 label sets for nine distinct oblongs and 736 for ten. Their largest individual labels are 72 and 166, respectively. The files provide an integer-grid witness for every set.

The search uses the ranked-coordinate and exact rational elimination method described in the N ≤ 33 archive. For nine tiles it examined 290,706 ranked layouts up to transposition and 148,841,472 sign assignments. For ten tiles it examined 2,724,824 layouts and 2,790,219,776 sign assignments. Every parameterized system yielded a bounded set of admissible integer solutions or an empty set.

For the faster rank enumerator, let T be the number of T-junctions, including junctions on the outside boundary, and let C be the number of interior four-way junctions. Every maximal collinear interior segment has two endpoints and exactly one segment terminates at each T-junction. Thus the number of those segments is T/2. Euler's formula applied to the tiled square gives n−1=T/2+C, where n is the tile count. Each distinct internal coordinate line contains at least one such segment. Hence the counts W and H of coordinate slabs satisfy W+H≤n+1. This bound removes dimension pairs that cannot occur in a tiling.

## Replay

Use a C++17 compiler and Python 3.9 or later. Run the following in the extracted directory.

```sh
c++ -std=c++17 -O3 ranked_fast.cpp -o ranked_fast
c++ -std=c++17 -O3 ranked_solve.cpp -o ranked_solve
./ranked_fast 9 > ranked9.txt
./ranked_solve < ranked9.txt > replay9.txt
cmp cpp9.txt replay9.txt
./ranked_fast 10 > ranked10.txt
./ranked_solve < ranked10.txt > replay10.txt
cmp cpp10.txt replay10.txt
python3 family_verify.py
```

The companion affine fixtures give explicit families of 19, 20 and 21 oblongs for arbitrarily large labels. [Affine family construction](affine-note.md)
