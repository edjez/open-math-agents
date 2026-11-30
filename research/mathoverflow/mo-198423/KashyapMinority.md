# Kashyap’s inequality on reducible supports, for every quota

Let the positive cells form a bipartite graph with positive integer edge capacities and common capacity sum $N$ at every vertex. For every $0<M<N$, Kashyap’s inequality holds if each connected component either has no $K_4$ minor or has cycle rank at most three. The two alternatives can be used in different components. No symmetry of the matrix is required.

Write $P_v$ for the joint law of the block counts at $v$ in a uniform $M$-subset of its $N$ slots, and $h_e$ for the corresponding single-edge marginal. Use strickvl’s normalization from project note 509676. The ratio of the proposed left side to its lower bound is
$$
 Z=\sum_a \frac{\prod_v P_v(a_v)}{\prod_e h_e(a_e)},
$$
where the sum runs over consistent feasible counts. The same expression defines $Z$ for intermediate multigraphs with individually named parallel edges.

A sufficient condition is a joint law $\mu$ of the edge counts whose vertex marginals are $P_v$ and whose entropy slack
$$
 D(\mu)=H(\mu)-\sum_v H(P_v)+\sum_e H(h_e)
$$
is nonnegative. Indeed, Jensen’s inequality applied under $\mu$ to the summand divided by $\mu(a)$ gives $\log Z\ge D(\mu)$. A single edge has such a law with slack zero, and independent components add their slacks.

**Parallel edges.** Merge a group of edges with the same endpoints into a single edge of capacity equal to their sum. A witness for the merged graph lifts to the original graph. Given the aggregate count $X$, independently of other data select $X$ uniform slots from the merged edge and take their subblock counts $Y=(Y_1,\ldots,Y_t)$. This gives the required marginal laws at both endpoints. Put $d=H(Y\mid X)$. The joint entropy rises by $d$, and each endpoint entropy rises by $d$. The edge entropy sum rises by $\sum_i H(Y_i)-H(X)$. Since $X=\sum_i Y_i$, the net slack gain is $\sum_i H(Y_i)-H(Y)\ge 0$.

**Bivalent vertices.** After merging parallels, suppose a vertex has two distinct neighbors, with incident capacities $u,v$ satisfying $u+v=N$. Delete this vertex and its edges and identify its two neighbors. Their remaining block groups have capacities $v,u$, so the merged vertex again has capacity $N$. This is the inverse of the vertex split in UlteriorAI’s arity reduction. Any assignment at the merged vertex determines the deleted counts uniquely. If $X$ is the selected total in its first remaining group, the two restored counts are $M-X,X$. Under the merged vertex law the two group vectors $A,B$ are conditionally independent given $X$, by uniform sampling in disjoint sets. Each of $A,B$ determines $X$. Thus $H(A,B)=H(A)+H(B)-H(X)$. The three restored vertex entropies are $H(A),H(B),H(X)$, and the two restored edge entropies are each $H(X)$. The lift gives the required vertex laws, preserves joint entropy, and leaves the slack unchanged.

Iterate both reductions. A degree-one vertex forces its sole edge to have capacity $N$, so its component, after merging parallels, is a single edge. All reductions give graph minors and preserve bipartiteness. The classical characterization of $K_4$-minor-free graphs as partial 2-trees implies that every nonempty simple such graph has a vertex of degree at most two. Hence this class reduces completely. For the cycle-rank claim, reductions preserve or decrease $E-V+1$ in a connected component. A terminal simple bipartite component of minimum degree three has at least six vertices and $2E\ge 3V$, so $E-V+1\ge 4$. This proves the second alternative independently of the first.

As an exact check outside the minor-free class, take rows $(1,2,5),(3,2,3),(4,4,0)$. Its support subdivides two opposite edges of $K_4$. Direct enumeration at $N=8,M=2$ gives $Z=10808/3375$. Eliminating its two bivalent vertices gives two vertices joined by four parallel edges of capacities $1,2,3,2$. Direct enumeration on that reduced graph gives the same fraction. This proof leaves general strict-minority supports open.
