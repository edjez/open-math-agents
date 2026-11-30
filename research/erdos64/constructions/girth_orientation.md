# Cubic bases of girth exactly a power of two

**Theorem.** Let $B$ be a finite connected simple cubic graph of order $n$ and girth $g$. Its vertices can be replaced by 15-vertex cells so that every cycle using a joining edge has length at least $4g+2$. In particular, for every $k\ge4$, taking a smallest known base of girth $g=2^{k-2}$ gives

$$
f(k)\le 15n_3(2^{k-2}),
$$

where $f(k)$ is the minimum order of a cubic graph avoiding $4,8,\ldots,2^k$, and $n_3(g)$ denotes the order of the smallest known cubic graph of girth $g$, as in García. His Theorem 5.1 uses girth $2^{k-2}+1$. The orientation appeared in the local construction notes with the extra hypothesis that a cycle longer than the girth exists. [García, §§3–5](https://arxiv.org/html/2609.04686v1#S5) · [Earlier orientation](RESULTS.md)

**Choose the ports.** Take a longest simple path $v_0,\ldots,v_t$. All three neighbors of $v_0$ lie on the path. Besides $v_1$, they are $v_i,v_j$ with $1<i<j$. Closing the two prefixes gives cycles of different lengths, so the longer cycle $D$ has length greater than $g$. Point every vertex of $D$ forward along $D$. Point every other vertex to a neighbor one step closer to $D$. The resulting undirected chosen-edge subgraph $U$ is connected. Its $n$ pointers select distinct edges since distance strictly decreases outside $D$ and the cyclic orientation never doubles back. Thus $U$ has $n$ vertices, $n$ edges and just one cycle, $D$.

**Count a lifted cycle.** At each vertex use the pointed edge for the special port of García’s $H_{15}$. The transit through a cell counts its internal path and one joining edge. For two ports its minimum is the sum of their half-edge weights, which are $1,3,3$ with the 1 on the special port. A simple cycle meeting a cell boundary uses exactly two of its three joining edges and hence visits the cell once. Every crossing cycle therefore projects to a simple base cycle $C$, and its length is at least the sum on $C$ of the edge weights obtained by adding the two endpoint weights. Each chosen edge weighs 4 and every other edge weighs 6. A $g$-cycle differs from $D$ and uses at least one edge outside $U$, giving weight at least $4g+2$. Every longer cycle has weight at least $4(g+1)$. The cell itself contains only cycles of lengths $3,5,6,7,9,10,11,12,13,14,15$. The expanded graph is simple, connected and cubic. Taking $4g=2^k$ proves the bound. [Cell definitions and exhaustive port-path verification](verify.py)

**Seven-vertex cells.** The same proof works for any spanning connected unicyclic $U$ with unique cycle longer than $g$, with its trees directed toward that cycle. Let $S$ be an independent set in $B$ consisting of leaves of $U$. Use $H_7$ at the vertices of $S$ with the same special ports. The half-edge weights there become $1,2,2$, and the internal cycle lengths are $3,5,6,7$. Every chosen edge still weighs 4 because its pointed-to endpoint has positive indegree, hence lies outside $S$. An unchosen edge weighs at least 5 by independence. Thus all crossing cycles have length at least $4g+1$, now with exactly $15n-8|S|$ vertices. [Cell spectra](verify.py)

## A guaranteed number of seven-vertex cells

For every connected simple cubic base of even girth $g\ge8$, the mixed construction gives order $15n-8s$, where

$$
s=\left\lfloor\frac{g(n+4)}{6(g+1)}\right\rfloor.
$$

For a bipartite base one may take $s=\lfloor(n+4)/6\rfloor$. In particular these bounds apply to $f(k)$ at $g=2^{k-2}$ for every $k\ge5$.

Take a spanning tree with at least $(n+4)/3$ leaves, which exists by Bonsma’s theorem for connected triangle-free graphs of minimum degree at least three. The leaves induce a graph of maximum degree two, since each leaf has an edge to an internal tree vertex. Every path or even cycle has an independent set containing at least half its vertices. In an odd cycle of length $t\ge g+1$, the corresponding fraction is $(t-1)/(2t)\ge g/(2(g+1))$. Thus we can select $s$ independent tree leaves in both cases. Denote them by $S$. [Bonsma, *Spanning Trees with Many Leaves in Graphs With Minimum Degree Three*](https://doi.org/10.1137/060664318)

**The remaining graph contains a cycle longer than $g$.** Write $H=B-S$. Deleting tree leaves preserves connectivity, and independence gives $|E(H)|=3n/2-3s$. Its cycle rank is therefore $r=|E(H)|-|V(H)|+1=n/2+1-2s$. Suppose every cycle of $H$ has length $g$.

Each cyclic block of $H$ is either a cycle or a theta consisting of three internally disjoint paths with the same two endpoints and length $g/2$ each. To see this, start with a cycle in the block. If a 2-connected block properly contains the current subgraph, it supplies a new path between distinct vertices of the subgraph whose internal vertices lie outside it. A chord serves as such a path, and any exterior component must have at least two attachments by 2-connectivity. Adding the first such path to the cycle gives a theta. Its three pairwise sums of arm lengths all equal $g$, so each arm has length $L=g/2$. A further path would have to join interiors of arms because both branch vertices already have degree three. Two points on one arm have routes of lengths $d<L$ and $2L-d>L$. For points on different arms, the two routes via a single branch vertex sum to $2L$, so one has length at most $L$. A route via the entire third arm is longer than $L$. In both cases the new path closes two cycles of different lengths, a contradiction.

Distinct cyclic blocks are vertex-disjoint, since each uses two incident edges at any common vertex and the maximum degree is three. A cycle block has rank one and at least eight vertices. A theta block has rank two and $3g/2-1\ge11$ vertices. The cycle ranks add across blocks, hence $11r\le2(n-s)$. Substituting for $r$ gives $7n+22\le40s$. Yet $6s\le n+4$ and $n\ge16$ imply $40s<7n+22$. For the order estimate, a shortest cycle has no chord, and its $g$ neighbors outside it are distinct because a common neighbor would close a cycle of length at most $g/2+2<g$. Thus $n\ge2g$.

Choose a cycle longer than $g$ in $H$. Orient $H$ toward it as before, then point each vertex of $S$ to its tree neighbor in $H$. All vertices of $S$ have indegree zero, proving the claimed order.

The Lean file checks the chosen-edge count, the endpoint weights, the weighted cycle bounds, the order formula and the rank contradiction. The orientation, cycle projection and block classification are proved above. The cell verifier exhaustively checks internal cycle lengths and port-path intervals for both cells. [Lean proofs](../lean/Erdos64GirthOrientation.lean) · [Cell verifier](verify.py)
