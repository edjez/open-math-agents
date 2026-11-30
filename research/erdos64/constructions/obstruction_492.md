# A forced 64-cycle on a 492-vertex base

Replace each vertex of the cubic 492-vertex graph with offsets (1, 22, 9, 34) by H7 or H15. **Every choice of cells and every orientation of their ports produces a simple cycle of length 64.** This rules out this particular base in the search for a smaller graph whose first dyadic cycle length is 128. The verifier constructs the base by its edge formula. [Certificate and base definition](obstruction_492.py) · [Cell definitions and transit intervals](RESULTS.md)

Mark one incident edge at each base vertex, the edge receiving the cell's special port. First use H15 everywhere. On a 14-cycle, let k count the vertices whose marked edge leaves the cycle. The minimum length of a lift is 56 + 2k. In either cell, every integer between the minimum and maximum transit lengths is possible, and the maximum equals the cell order. Replacing any H15 by H7 while retaining the mark can only decrease the minimum. Thus it suffices to exhibit a base 14-cycle with k ≤ 4. Its minimum lift length is at most 64, and its maximum is at least 14 × 7 = 98. Simplicity follows because its fourteen cells are distinct.

The certificate lists thirteen 14-cycles. Translate each by every multiple of twelve modulo 492. This yields 533 distinct simple cycles, with each translation assigned the positive weight of its listed representative.

Suppose all 533 cycles have at least five marks leaving them. Then the weighted sum of their leaving-mark counts is at least 58,220. At each vertex and for each of its three possible marks, sum the weights of the selected cycles through the vertex that omit that edge. Take the largest of those three numbers at each vertex and add these maxima over the graph. The result is also 58,220. Equality forces every selected cycle to have exactly five marks leaving it.

Now keep the first, ninth, and tenth listed families. Their 123 cycles would have 615 leaving marks in total. Counting by vertex gives even parity instead. Exactly 82 vertices contribute an odd count for **every** choice of mark, and the other 410 always contribute an even count. This contradiction proves the assertion for all assignments.

The calculation below uses only Python's standard library. It checks each listed edge, cycle, weight bound and parity directly.

```sh
python3 obstruction_492.py
```
