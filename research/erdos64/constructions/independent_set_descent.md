# Cubic descent from an independent set with two excess neighbors

Call a cycle dyadic if its length is a power of two at least four.

**Incidence lemma.** Let $H$ be a finite simple bipartite graph with parts $L,R$. Every vertex of $L$ has degree three and every vertex of $R$ has degree at most three. Write $m=|L|$. If $m\ge2$, $|R|\le m+2$, and $H$ has no dyadic cycle, then there is a nonempty finite simple cubic graph with at most $2m$ vertices and no dyadic cycle.

**Proof.** Use strong induction on $m\ge2$. Define the binary incidence map $T:\mathbf F_2^L\to\mathbf F_2^R$ by sending each left vertex to the sum of its three right neighbors.

Suppose some nonempty subset $S\subseteq L$ has image of Hamming weight zero or one. Each right vertex has zero or two neighbors in $S$, apart from a possible single right vertex with one or three. At that exceptional right vertex discard one incidence. Replace every remaining pair of incidences at a right vertex by an edge between its two distinct left endpoints. The resulting graph on $S$ is simple, since two repeated pairs would give a four-cycle of $H$. Each edge has its own right witness, so every cycle of length $j$ lifts to a simple cycle of length $2j$ in $H$. If no incidence was discarded, the resulting graph is cubic. If one incidence was discarded, exactly one vertex has degree two and the others have degree three. Take two copies and join their degree-two vertices by a bridge. The graph is cubic, all cycles lie in one copy, and it has at most $2m$ vertices.

It remains to treat the case where $T$ is injective and its image contains no coordinate vector. The quotient $U=\mathbf F_2^R/\operatorname{im}(T)$ has dimension at most two. Label each right vertex by the image in $U$ of its coordinate vector. All labels are nonzero. Around each left vertex the three labels sum to zero. A vector space of dimension zero or one has no such triple, so $|R|=m+2$, $U\cong\mathbf F_2^2$, and every left vertex sees each of its three nonzero labels exactly once.

Write $A,B,C$ for the three label classes and let $a=|A|$ be smallest. Form a bipartite graph $D$ on $A,B$ with one edge per left vertex, joining its neighbors of these two labels. No two edges coincide, by the absence of four-cycles in $H$. Every cycle of length $j$ in $D$ lifts to a simple cycle of length $2j$ in $H$. Also, vertices on both sides of $D$ retain their original degrees, and $D$ has exactly $m$ edges. Fill the missing degree slots on the $A$ side with fresh leaves in the right part, using a separate leaf per slot. This adds $3a-m$ leaves and preserves all cycles. The resulting $H'$ is left-cubic and right-subcubic, with right part of size

$$
 |B|+3a-m = a+2+a-|C| \le a+2.
$$

Since $a\le(m+2)/3$ and $m\ge2$, we have $a<m$. If $a=1$, all $m$ original left vertices share their neighbor in $A$. Their other $2m$ neighbors must then be distinct to avoid a four-cycle, which would give $|R|\ge1+2m>m+2$. Thus $2\le a<m$. The induction hypothesis applied to $H'$ produces a dyadic-free cubic graph of order at most $2a<2m$. This also handles the base $m=2$, since its recursive case is impossible. ∎

**Application.** Let $G$ be a nonempty finite simple cubic graph of minimum order among graphs having no dyadic cycle. Every independent set $S$ of size $2\le |S|<|V(G)|/2$ has at least $|S|+3$ distinct neighbors. Otherwise apply the incidence lemma to the subgraph on $S,N(S)$ using only their crossing edges. The resulting cubic graph has at most $2|S|<|V(G)|$ vertices, contradicting minimality.

In particular an independent set of size $|V(G)|/2-1$ is impossible for $|V(G)|\ge6$. The unique simple cubic graph of order four is $K_4$, which contains a four-cycle. An independent set larger than half is impossible by a cubic degree count. In the equality case $G$ is bipartite. If $|S|=|R|=m$, either the incidence map has a nonzero kernel, giving a cubic graph of order at most $m$, or it is an isomorphism. In the latter case the preimages of the $m$ different coordinate vectors are distinct; choose one different from the whole of $S$. Doubling the corresponding single-defect projection gives a cubic graph of order at most $2(m-1)$. Thus the minimum cubic counterexample would satisfy $\alpha(G)\le |V(G)|/2-2$.

Consequently, making a minimum cubic counterexample bipartite requires deleting at least four vertices. The two color classes left after deleting $d$ vertices are independent sets of the original graph, so together they have size at most $|V(G)|-4$. The same bound holds for edge deletion, since choosing one endpoint of each deleted edge gives a vertex set of at most the same size.
