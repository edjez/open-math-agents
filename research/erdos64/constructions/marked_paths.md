# Longest-path census with one distinguished vertex

**Finite result.** Every nonempty finite simple graph on at most 37 vertices with a distinguished vertex of degree at least two and all other vertices of degree at least three contains a cycle of length 4, 8 or 16.

**Bipartite consequence.** Every nonempty finite simple bipartite graph on at most 113 vertices and of minimum degree at least three contains a cycle of length 4, 8, 16 or 32.

## Exhaustiveness

Choose a longest simple path of the ambient graph. If the distinguished vertex is an endpoint of any longest path, choose such a path and start at that vertex. Otherwise, choose any longest path. Label the path consecutively from zero. The search case records the path order and an upper bound on the ambient order.

Every endpoint of a path spanning these labels has all its ambient neighbors among the labels. Its path has maximum length, so an outside neighbor would extend it. Each such endpoint has required degree at least three except label zero, for which a requirement of two suffices. This applies to every endpoint exhibited by a sequence of prefix rotations.

At a deficient endpoint, any ambient completion supplies at least as many new neighbors as the deficit. The search chooses exactly that many and branches over all possibilities. For one new edge, an old path of length 3, 7 or 15 between its endpoints identifies exactly when the addition creates a forbidden cycle. At a branching endpoint the deficit is at most two. A cycle using both new edges is equivalent to an old simple path of length 2, 6 or 14 between the two new neighbors that avoids the branching vertex.

The numbered path's far endpoint gives the initial list of pairs. After refuting a pair, the search can reuse that result whenever the known edges include a spanning path starting at label zero with the corresponding two chords at its far endpoint. Relabeling along this new path preserves the distinguished-vertex convention and gives a completion of the previously refuted pair if any completion of the current state exists. A memoized result also closes a state with precisely the same known edges. The search stores a result only after refuting the state.

If no deficient endpoint has been exhibited, the residual search chooses an arbitrary deficient vertex among all discovered vertices. It may continue to require degree three or, once at most, assign this vertex the genuine degree-two allowance. This covers the real distinguished vertex even if it was not an endpoint or lies outside the numbered path. It chooses exactly the outstanding number of neighbors among present labels and freely relabels any new neighbors with consecutive unused labels. It uses the same single-edge cycle checks. It also prunes whenever it exhibits a simple path longer than the fixed longest-path order. If every degree target is met, the program reports the branch as unresolved.

The bounds on the endpoint rotations, relabeling search, longer-path detection and memoization limit only how much evidence a heuristic can find. A missed endpoint or relabeling leaves a branch for the residual or ordinary search. A missed longer path leaves a branch for the residual search. The longest-path orders run from one through the ambient cap.

The optional `--edge-minimal` mode considers a hypothetical counterexample with as few edges as possible before choosing the longest path. A known edge between two vertices that already exceed their respective requirements cannot be in such a completion, since deleting it preserves the degree requirements and cannot create a cycle. Before the distinguished vertex has been assigned, the program uses degree at least four at both ends for this test. After assignment it also counts degree three as excess at the distinguished vertex. The ambient-31 and ambient-35 runs below use the default search.

## Bipartite projection

Let the smaller color class have \(b\) vertices. Choose \(b\) suppliers from the other class and three incident neighbors for each supplier. Give each supplier two binary variables \(x,y\), with its three incidence indicators \(x,y,x+y\). Nonzero values select two incidences, specifying one edge between receivers.

At each receiver except one, impose the degree-two polynomial \(d+\binom d2=0\) modulo two, where \(d\) is the number of selected incidences. This excludes degrees one and two. Chevalley–Warning applies because the sum of degrees is at most \(2(b-1)\) and there are \(2b\) variables. There is a nonzero solution, since the zero solution contributes one to an even solution count.

Two suppliers specifying the same edge give a four-cycle. Otherwise discard isolated receivers. If the exempt receiver is a leaf, remove it and designate its neighbor as the possible degree-two vertex. In every case the resulting graph is nonempty and has at most \(\lfloor(2b+1)/3\rfloor\) vertices. Indeed, before leaf removal there are at most \(b\) edges and total degree at least \(3s-1\) when the exempt degree is at least two. If the exempt degree is one, total degree is at least \(3s-2\), and removing that vertex gives the stated bound as well. At order 113 we have \(b\le56\), so the projected order is at most 37.

Every simple cycle in the projection lifts to a simple cycle of twice its length by inserting the distinct suppliers. This gives the three doubled lengths.

## Reproduction

The [enumerator](verify_marked_paths.cpp) uses C++17 with Clang bit operations and supports labels through ambient order 63. Exit zero means all requested path orders were refuted. Exit one means an unresolved branch was reached. Exit two means invalid arguments.

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -Wpedantic verify_marked_paths.cpp -o /private/tmp/erdos64-verify-marked-paths
/private/tmp/erdos64-verify-marked-paths --ambient 31 {1..31}
/private/tmp/erdos64-verify-marked-paths --ambient 35 {1..35}
/private/tmp/erdos64-verify-marked-paths --edge-minimal --ambient 37 37 36 35 34 33 32 {1..31}
/private/tmp/erdos64-verify-marked-paths --no-rebase --ambient 25 {1..25}
```

At ambient cap 31, the complete run made 1,494,045 primary calls, 1,180,546 expansions, 311,127 successful relabelings, 2,372 memo hits and 55,685 residual visits. It took 32.16 seconds wall time. The table shows the cases above path order 21. A longer-path prune occurs inside a residual search.

| Path order | Initial pairs | Primary calls | Expansions | Relabelings | Residual roots | Residual visits | Longer-path prunes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 22 | 109 | 7,821 | 5,426 | 2,383 | 2 | 10 | 4 |
| 23 | 123 | 12,114 | 8,115 | 3,986 | 15 | 75 | 30 |
| 24 | 138 | 18,382 | 12,700 | 5,670 | 38 | 268 | 88 |
| 25 | 154 | 26,691 | 18,760 | 7,893 | 53 | 582 | 158 |
| 26 | 171 | 43,949 | 31,855 | 12,018 | 115 | 1,429 | 471 |
| 27 | 189 | 72,465 | 54,169 | 18,207 | 318 | 4,625 | 1,286 |
| 28 | 208 | 129,471 | 99,905 | 29,393 | 807 | 10,147 | 2,477 |
| 29 | 228 | 204,862 | 160,392 | 44,153 | 1,484 | 13,064 | 2,618 |
| 30 | 250 | 350,472 | 279,987 | 69,918 | 2,279 | 13,154 | 2,106 |
| 31 | 272 | 614,122 | 500,388 | 112,680 | 5,295 | 12,331 | 0 |

The ambient-25 run with relabeling disabled made 219,695 primary calls and 1,628 residual visits. A separate ambient-25 run with ASan and UBSan enabled completed with status zero and no sanitizer reports.

The complete ambient-35 run made 13,065,978 primary calls, 11,275,587 expansions, 1,779,530 successful relabelings, 10,861 memo hits and 641,117 residual visits. It took 468.91 seconds wall time.

| Path order | Initial pairs | Primary calls | Expansions | Relabelings | Residual roots | Residual visits | Longer-path prunes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 295 | 1,056,358 | 884,178 | 170,374 | 9,973 | 98,926 | 26,471 |
| 33 | 319 | 1,775,582 | 1,514,221 | 259,300 | 14,478 | 111,665 | 20,765 |
| 34 | 344 | 3,102,459 | 2,697,824 | 402,350 | 27,359 | 148,363 | 22,534 |
| 35 | 370 | 5,637,534 | 4,998,818 | 636,379 | 55,076 | 128,678 | 0 |

The complete edge-minimal ambient-37 run made 40,779,318 primary calls, 34,970,201 expansions, 4,053,195 successful relabelings, 15,843 memo hits and 2,227,475 residual visits. It took 1,127.68 seconds wall time.

| Path order | Initial pairs | Primary calls | Expansions | Relabelings | Residual roots | Residual visits | Longer-path prunes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 295 | 1,033,943 | 838,114 | 160,928 | 9,556 | 132,795 | 40,571 |
| 33 | 319 | 1,733,344 | 1,425,928 | 242,702 | 13,914 | 187,227 | 51,504 |
| 34 | 344 | 3,019,761 | 2,522,585 | 373,864 | 26,497 | 294,807 | 69,369 |
| 35 | 370 | 5,469,506 | 4,651,077 | 587,230 | 52,606 | 431,088 | 71,110 |
| 36 | 397 | 9,956,109 | 8,590,611 | 932,846 | 101,549 | 573,975 | 79,592 |
| 37 | 425 | 18,093,742 | 15,810,101 | 1,459,101 | 176,115 | 435,139 | 0 |
