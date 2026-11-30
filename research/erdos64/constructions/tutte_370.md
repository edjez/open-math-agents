# A cubic graph on 370 vertices with first power-of-two cycle length 64

The explicit graph below gives **f(5) ≤ 370**. Here f(5) is the smallest order of a simple cubic graph avoiding cycles of lengths 4, 8, 16 and 32. García's Theorem 4.2 gives the upper bound 450 using the same base graph. [Graph in graph6 format](tutte_370.g6) · [Verifier](tutte_370.py) · [García's paper](https://arxiv.org/html/2609.04686v1#S4)

Use the Tutte–Coxeter graph whose two parts are the 15 unordered pairs and the 15 perfect matchings on six symbols. Join a pair to each matching containing it. Replace 20 vertices by García's 15-vertex cell and ten vertices by the seven-vertex cell. The verifier specifies the port assignments in lexicographic order and reconstructs the graph byte for byte. The graph is connected, every vertex has degree three and it has 555 edges.

A simple cycle within a single cell has no power-of-two length, by direct enumeration. A cycle leaving a cell uses an even number of its three external edges and hence uses exactly two. Contracting the visited cells gives a simple cycle in the base. At each visit, enumerate the simple paths between the selected ports and add one outgoing external edge. The minimum length of a crossing cycle is the minimum over base cycles of the sum of these per-visit minima. Choices in different cells are independent.

The verifier enumerates all 41,400 undirected simple cycles of the base exactly once. The smallest crossing length is 33. The verifier also constructs a simple cycle of length 64, checks every edge in the expanded graph and prints the witness in the supplied graph6 labeling. These checks establish both the four excluded lengths and the first power-of-two length attained.

Run the standard-library Python verifier from this directory.

```sh
python3 tutte_370.py
```

The graph6 file has SHA-256 `fc007dd560248c68712a7afc6d6c23da22c0d3600ca49e74f46d02b41cf3201b`.
