# Order-15 symmetry forces a 64-cycle on García’s affine base

Every marking of García’s 930-vertex base invariant under an order-15 subgroup of the left affine action has a 14- or 15-cycle whose 15-cell expansion contains a 64-cycle. The certificate checks only those two base lengths. Combined with the previously certified exclusions for translations and full point stabilizers, this implies that every avoiding marking has **at least 93 distinct left translates**. The unrestricted orientation problem is open. [García, §5](https://arxiv.org/html/2609.04686v1#S5) · [Original graph data](https://doi.org/10.5281/zenodo.22180583)

The subgroup fixing zero consists of the 15 maps $x↦dx$ with $d^{15}=1$. Its 62 left orbits on affine maps $x↦ax+b$ are distinguished by $b/a$ and $a^{15}$. Every order-15 subgroup fixes a field point, the average of its orbit of zero, since 15 is invertible modulo 31. Conjugating brings that point to zero. Inside its cyclic point stabilizer there is just one subgroup of order 15. The order of the stabilizer of an avoiding marking divides 30 by the translation exclusion. With both orders 30 and 15 excluded, it is at most 10.

For a base cycle of length $l$ with $k$ marks outside the cycle, the 15-cell minimum is $4l+2k$, and the available lengths extend without a gap past 64. An avoiding marking must therefore attain at least five outside marks at length 14 and three at length 15. On the 62 orbits the two word families of length 14 yield 62 and 31 inequalities. The length-15 family yields six. Two of these inequalities repeat the same $t$-mark 15 times and hence force that mark.

The certificate splits a remaining orbit into three possible marks at each of 848 nodes. Each of its 1,697 leaves supplies nonnegative integer multipliers for the cycle inequalities. After adding those inequalities, the maximum possible left side is bounded by summing, over orbits, the largest coefficient of an allowed mark. The checker verifies that this upper bound falls strictly below the required right side at every leaf. It checks all three children at every split and verifies the subgroup orbits and graph6 reconstruction. No solver is needed to replay the certificate. [Integer verifier](verify.py) · [Certificate](order15-tree.json.xz) · [Replay log](replay.log)

Run from this directory with Python 3.9 or later.

```sh
python3 verify.py
```
