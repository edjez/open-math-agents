# Order-10 symmetry on García’s order-930 affine graph

OR-Tools CP-SAT returned **INFEASIBLE in all five possible cases** for an orientation invariant under a subgroup of order 10. These are solver-replayed results. The separate order-15 result has a solver-independent integer certificate. Combining the order-10 results with the earlier exclusions implies that an avoiding orientation must have at least **155 distinct left translates**. The unrestricted orientation problem remains open. [García, §5](https://arxiv.org/html/2609.04686v1#S5) · [Original graph data](https://doi.org/10.5281/zenodo.22180583)

An order-10 subgroup fixes a field point, since the average of its orbit of zero exists modulo 31. Conjugate to the stabilizer of zero, it is the subgroup of multipliers $d^{10}=1$. It acts freely on the 930 affine maps. Its 93 left orbits are distinguished by $b/a$ and $a^{10}$. Let $n$ be the number of these orbits marking the involution edge. The 62 disjoint 15-cycles require at least 186 such vertex marks and the average over the translates of either 14-cycle word bounds their number by 232. Thus $19≤n≤23$. Since the stabilizer of an avoiding marking has order dividing 30 and orders 30, 15 and 10 are excluded, its order is at most six.

The replay enumerates all simple cycle words through length 16 and all their translates. At lengths 14, 15 and 16, the required numbers of outside marks are 5, 3 and 1. Both 14-cycle words omit $g,G,t$ with multiplicities $6,6,2$. Over all 930 translates, the sum of the outside counts is $6(930-10n)+2(10n)$. After subtracting five from each count and dividing by ten, the weighted sum of the excesses equals $93-4n$. Each row weight is its observed multiplicity divided by ten. This redundant equality accelerates the integer solve. [Solver and model](replay.py) · [Native replay log](replay.log)

Run from this directory using Python 3.12.

```sh
python3.12 -m venv /tmp/erdos64-affine-order10-venv
/tmp/erdos64-affine-order10-venv/bin/python -m pip install ortools==9.15.6755
/tmp/erdos64-affine-order10-venv/bin/python replay.py
```
