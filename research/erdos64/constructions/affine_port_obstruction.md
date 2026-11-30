# Two of García’s open affine orientation instances force a 64-cycle

**The 812-vertex and 1,332-vertex affine Cayley bases in Section 5 of García’s paper admit no orientation of the H15 replacement avoiding a 64-cycle.** The proof allows H7 cells as well, in any mixture and orientation. It also gives a short certificate for the previously excluded 506-vertex base. The 930-vertex instance is a separate question. [Paper, Section 5](https://arxiv.org/html/2609.04686v1#S5) · [Author’s graph data](https://doi.org/10.5281/zenodo.22180583)

## Two cycle shapes suffice

Use the right Cayley graph on the affine maps over the field with p elements. Its generators are g, its inverse G, and the involution t. Each vertex chooses one of those three outgoing edges as its marked port. On a base 14-cycle, each vertex has exactly one edge leaving the cycle. If k of the marks point outside, the minimum lifted length for H15 cells is 56 + 2k. Switching cells to H7 can only lower that minimum, and the maximum lift length remains at least 98. All intermediate lengths occur. Thus avoiding 64 would require at least five outside marks on every 14-cycle. [Cell paths](RESULTS.md)

Let N be the group order and T the total number of vertices marking their t-edge. Suppose a simple 14-cycle has omitted-generator counts (4,4,6), in the order (g,G,t). Left-translate the cycle by every group element, counting repetitions. Each of its positions visits each vertex exactly once, and left translation preserves the right generator that is omitted. The total number of outside marks over those N cycles is 4(N − T) + 6T. If every cycle had at least five outside marks, this would imply **2T ≥ N**.

A second cycle with omitted-generator counts (6,6,2) instead gives 6(N − T) + 2T ≥ 5N, implying **4T ≤ N**. Both inequalities cannot hold for N > 0. Consequently some 14-cycle has at most four outside marks and lifts to a simple 64-cycle.

## The witnesses

Here g acts by x ↦ ax + 1, G is its inverse, and t acts by x ↦ −x. Starting from the identity, multiply on the right by each successive letter.

| p | a | Base order | Cycle with counts (4,4,6) | Cycle with counts (6,6,2) |
|---:|---:|---:|---|---|
| 23 | 5 | 506 | `ggggtGGGtgtGGt` | `ggtgtGGtGtgtGt` |
| 29 | 3 | 812 | `ggtgggtGGGGtGt` | `ggtGtGtGtGtgtg` |
| 37 | 5 | 1,332 | `ggtGGtgggtGGGt` | `ggtGtGtggtGtGt` |

The Python certificate checks that each word visits fourteen distinct vertices before returning to the identity, and verifies each omitted-generator count. It reconstructs all three graph6 files byte-for-byte in the author’s labeling. Lean verifies the general translation-counting identity, the deduction that one translate has at most four outside marks, and the closure, distinct prefix vertices, and actual omitted-port counts of all six explicit words. The six concrete checks use kernel reduction. [Python certificate](affine_port_obstruction.py) · [Lean proof](../lean/Erdos64CayleyPorts.lean)

```sh
python3 affine_port_obstruction.py
```

Passing the directory of García's extracted graph6 files as an argument also compares those files with the reconstructions.
