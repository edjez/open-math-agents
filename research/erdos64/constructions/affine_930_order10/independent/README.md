# Integer certificates for two order-10 cases

The 930-vertex affine graph with order-10 symmetry has no avoiding marking with 22 or 23 marked involution-edge orbits. This supplement certifies two of the five cases covered by the CP-SAT replay of the full order-10 exclusion.

For either 14-cycle word, a translated inequality has outside count $L_i$ and integer weight $w_i$ equal to its multiplicity among 930 translates divided by ten. If $n$ vertex orbits mark the involution edge, then $∑w_i(L_i-5)=93-4n$. The second word has three weight-one inequalities whose coefficients are all even. Each of these counts must reach at least six. At $n=23$ the available total excess is one, so the three inequalities give a contradiction.

For $n=22$, the checker first rounds each lower bound to a multiple of the greatest common divisor of its coefficients. Subtracting these compulsory excesses from the weighted total gives a valid upper bound on each remaining excess. The tree then branches on the three possible marks of an orbit. At each leaf the verifier subtracts fixed contributions and the minimum coefficient per free orbit, then divides by the greatest common divisor of the remaining coefficients and rounds the requirement upwards. It verifies a nonnegative integer combination of these inequalities whose required total exceeds the largest attainable score. This last step uses integer arithmetic only. [Verifier](verify.py) · [Certificate](22.json.xz) · [Replay](replay.log)

Run from this directory with Python 3.9 or later.

```sh
python3 verify.py
```
