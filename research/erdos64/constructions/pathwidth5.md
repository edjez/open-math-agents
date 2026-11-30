# A pathwidth restriction on Erdős–Gyárfás counterexamples

**Theorem.** Every nonempty finite simple graph of pathwidth at most five and minimum degree at least three contains a cycle of length 4, 8 or 16. Consequently any counterexample to Erdős–Gyárfás has pathwidth at least six.

The following finite enumeration proves the theorem. It requires no restriction on maximum degree, connectivity, graph order, or minimality.

Choose an ordering witnessing vertex separation at most five. At every prefix its frontier consists of the old vertices having a neighbor past the prefix. The frontier always has size at most five. Such an ordering exists exactly when pathwidth is at most five. [Kinnersley](https://doi.org/10.1016/0020-0190(92)90234-M)

A state is the entire prefix graph H and its marked frontier F. Start with the empty graph and empty frontier. The successors are given by these rules.

1. Add one new vertex v and try every neighbor set S contained in F. No forgotten vertex can be adjacent to v.
2. Discard the extension precisely when two distinct vertices of S are the ends of a simple path of length 2, 6 or 14 in H. Indeed, deleting v from a newly created forbidden cycle gives exactly one of those paths. Conversely, the two new edges complete such a path to a forbidden cycle. Old cycles have already been checked.
3. Let A be the union of F and the singleton containing v. Mark all vertices of A whose degree is below three in the new graph. Among the remaining vertices of A, try every subset as additional marks, subject to at most five marks in total. A vertex of degree below three still needs a future neighbor. A vertex of degree at least three can either receive a future neighbor or be forgotten. The next state retains its entire graph, including forgotten vertices.

At each order merge states when a graph isomorphism maps one marked set onto the other. All three transition rules and acceptance are invariant under such an isomorphism. The canonical encoding retains the full adjacency matrix and frontier bits, so equality of encodings implies colored isomorphism. Hash collisions in the C++ hash table have no effect because the table compares the encoding strings for equality.

Induction on prefix length shows that every prefix of a putative counterexample occurs up to colored isomorphism. In particular its final graph would be reached with empty frontier. Every reached nonempty state with empty frontier would itself have minimum degree at least three, since all forgotten vertices met the degree requirement at their last appearance.

**Enumeration.** Neither implementation finds a nonempty state with empty frontier. At order 35 there are four admissible states. None has any admissible successor, so no larger counterexample can occur. The layer sizes at orders 0 through 36 are

```text
1 1 2 4 10 27 41 80 200 521 1070 1668 2140 2634 3524 5314 8527 12980
16716 17222 14225 9759 5951 3724 3038 3047 2797 2082 1245 582 208 86
67 47 20 4 0
```

The C++ program prints every layer and returns success only after checking the expected counts and reaching an empty layer. It uses only the C++ standard library and GCC-compatible bit intrinsics. The Python alternative uses only the standard library.

```sh
clang++ -O3 -std=c++17 verify_pathwidth5.cpp -o verify-erdos64-pathwidth5
./verify-erdos64-pathwidth5
python3 verify_pathwidth5.py
```

**The cutoff 16 is sharp.** A 24-vertex cubic graph with this ordering is specified below by listing, in vertex order 0 through 23, the earlier neighbors of each vertex.

```text
() (0) () (1) (2,3) (3,4) (0) (5) (0,1,2) (6) (6,9) (2)
(11) (11,12) (12) (10) (13,15) (14,15,16) (14) (7,18) (18,19) (9) (20,21) (7,21,22)
```

Its largest frontier has size five. Direct simple-cycle enumeration finds zero cycles each of lengths four and eight, and 228 of length sixteen.

Restricting the same search to frontier size four reaches two states at order 19 and none at order 20. For frontier size three a direct human proof gives the stronger set of lengths 4 and 8. Bachtler and Heinrich developed a general algorithm for finding unavoidable subgraphs at bounded pathwidth. [Bachtler and Heinrich](https://arxiv.org/abs/2010.08373)
