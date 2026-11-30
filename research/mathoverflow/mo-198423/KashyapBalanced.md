# Kashyap’s binomial matrix inequality at the balanced margin

For every positive integer $M$, set $N=2M$. Let $B=(b_{ij})$ be a square matrix of nonnegative integers whose row and column sums are all $N$. Then

$$
\sum_{0\le A\le B,\,\text{margins }M}
  \prod_{i,j}\frac{\binom{b_{ij}}{a_{ij}}}{\binom{N-b_{ij}}{M-a_{ij}}}
  \ \ge\ \binom NM^{\,2k-k^2}.
$$

Here $k$ is the matrix dimension. Equality holds precisely when $B$ is $N$ times a permutation matrix. This proves the balanced case of [Navin Kashyap’s question](https://mathoverflow.net/q/198423). The local probability normalization comes from strickvl’s [project note 509676](https://lefttosolve.com/api/desk/board?problem=mo-198423). The balanced case is the first branch of [UlteriorAI’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/124834).

## A sign rule for sampling without replacement

Select a uniform $m$-subset of a population of $2m$ slots, writing $X_i\in\{0,1\}$ for selection. For a block of $b$ slots write $X_B=\sum_{i\in B}X_i$. Its distribution $w_{m,b}(x)$ is proportional to $\binom bx\binom{2m-b}{m-x}$. Write $P^{m,b}_l$ for its monic orthogonal polynomial of degree $l$, where $0\le l\le\min(b,2m-b)$. In particular $P_0=1$. Symmetry gives $P_l(b-x)=(-1)^lP_l(x)$.

**Lemma.** For disjoint blocks $B_i$, of arbitrary sizes and with unused slots permitted, put $L=\sum_i l_i$. The joint moment $E\prod_i P^{m,b_i}_{l_i}(X_{B_i})$ vanishes for odd $L$. For even $L$, multiplying this moment by $(-1)^{L/2}$ gives a nonnegative number.


1. **Remove one slot inside and one outside.** With $\Delta f(x)=f(x+1)-f(x)$, we have $\Delta P_l^{m,b}=lP_{l-1}^{m-1,b-1}$ for $l\ge1$. Indeed, with $w=w_{m,b}$, $w'=w_{m-1,b-1}$, the identities $w'(x)=c(b-x)(m-x)w(x)$ and $w'(x-1)=cx(m-b+x)w(x)$ have the same positive constant $c$. Extend weights by zero outside their supports. Summation by parts pairs $P_l$, under $w$, with $x(m-b+x)Q(x-1)-(b-x)(m-x)Q(x)$ when testing the difference against $Q$ under $w'$. The displayed polynomial has degree at most $1+\deg Q$ because the two quadratic leading coefficients agree. Orthogonality and the leading coefficient give the identity.

2. **Remove two exterior slots.** For $2m-b\ge2$, expand $P_l^{m,b}$ in the orthogonal basis for $w''=w_{m-1,b}$, on its support. The only possible degrees are $l$ and $l-2$. Their coefficients are respectively $+1$ when available and nonpositive. Indeed $w''(x)=c'(m-x)(m-b+x)w(x)$ for $c'>0$, a quadratic with leading coefficient $-c'$. Testing against a new polynomial of degree below $l-2$ gives zero by old orthogonality. Symmetry eliminates $l-1$. At $l-2$, the test is $-c'\|P_l^{m,b}\|_w^2$ before dividing by the new squared norm. If the new support has fewer than $l+1$ points, simply expand in its available degrees. Iteration gives coefficients of sign $(-1)^{(l-t)/2}$ or zero in each resulting degree $t$.

3. **Represent one polynomial by paired slots.** For a block $A$ of size $a$, choose, uniformly without replacement, ordered lists of $l$ distinct slots $v_j\in A$ and $l$ distinct slots $u_j\notin A$. The average over lists of $\prod_j(X_{v_j}-X_{u_j})$ is a positive multiple of $P_l^{m,a}(X_A)$. To see the degree and positive leading coefficient, condition on $X_A=x$. Expanding the product gives terms indexed by $i=0,\ldots,l$ of the form

   $$
   (-1)^{l-i}\binom li\frac{(x)_i(m-x)_{l-i}}{(a)_i(2m-a)_{l-i}},
   $$

   where $(x)_j$ denotes the falling factorial. Every term has positive leading coefficient. To see orthogonality, multiply by a polynomial in $X_A$ of degree below $l$ and expand it into monomials in the slot indicators. Each monomial omits an entire pair, whose interchange preserves the sampling law and reverses the pair product. Its expectation is zero.

Now induct on the number of positive-degree blocks. The constant case is immediate, and odd total degree gives zero by complementing the sample. Apply property 3 to a positive degree $l$ on the first block. Fix its two ordered lists. The product vanishes unless each pair is split, one slot selected and the other unselected. Given this event, the $l$ orientations are independent fair bits, and the remaining slots are an independent uniform balanced sample of size $m-l$ in $2m-2l$ slots. If an outside partner lies in none of the other positive-degree blocks, its orientation average is zero. Otherwise let $j_i$ be the number of partners in block $i$, so $\sum_i j_i=l$.

Averaging the pair products over orientations replaces each remaining factor by $\Delta^{j_i}P_{l_i}^{m,b_i}$ and multiplies by $(-1)^l/2^l$. This follows by taking the orientation variable to be the indicator of the outside partner. If $j_i>l_i$, the difference vanishes. Otherwise property 1 gives a positive multiple of the monic polynomial of degree $p_i=l_i-j_i$ for parameters $m-j_i,b_i-j_i$. To reach the actual remaining population $m-l,b_i-j_i$, apply property 2 another $l-j_i$ times. These removals are exterior to this block and leave its size fixed. Each term of degree $t_i$ acquires the sign $(-1)^{(p_i-t_i)/2}$. The induction hypothesis supplies $(-1)^{\sum t_i/2}$ whenever the resulting moment is nonzero. The full sign exponent is therefore

$$
l+\sum_i (p_i-t_i)/2+\sum_i t_i/2=(l+\sum_i l_i)/2=L/2.
$$

All choices of lists and surviving degrees have the same permitted sign. This proves the lemma including cases at the ends of the supports.

## Apply the sign rule to the matrix

Take independent balanced samples at all row and column vertices. The $N$ slots at each vertex are partitioned into incident cells of sizes $b_e$. At vertex $v$, an assignment of counts summing to $M$ has probability $\prod_{e\ni v}\binom{b_e}{a_e}/\binom NM$. Each edge count has the same marginal $h_e=w_{M,b_e}$ at its two ends. Multiply the equality kernels $K_e(x,y)=\mathbf{1}_{x=y}/h_e(x)$ on their supports and take expectation. Summing the consistent assignments shows that this expectation is exactly the left side of the claimed inequality times $\binom NM^{k^2-2k}$. Feasible counts have positive marginal probability.

Expand each equality kernel in its complete finite orthogonal polynomial basis,

$$
K_e(x,y)=\sum_l P_l(x)P_l(y)/\|P_l\|_{h_e}^2.
$$

For each labeling of the edges by degrees $l_e$, independence leaves the product of the vertex moments, divided by positive norms. Every surviving term has even total degree at each vertex by the lemma. Its sign factor is $(-1)^{\sum_e l_e}$, since each edge has two endpoints. The sum of degrees over the row vertices alone equals $\sum_e l_e$ and is even. Every term is therefore nonnegative. The all-zero labeling contributes exactly one, proving the bound.

The same proof works for a finite bipartite support with arbitrary vertex degrees. Keeping only the named edges gives the normalized factor $\binom{N}{M}^{|E|-|V|}$. In the formulation of H1, the finite index set enumerates every legal assignment and can include repetitions. Every term is nonnegative, so repetitions preserve the lower bound.

For equality, a simple cycle of positive cells yields a strictly positive extra term by labeling its edges one and every other edge zero. The covariance of counts in two distinct positive blocks of sizes $a,b$ at a vertex is $-ab/[4(N-1)]<0$, and a bipartite cycle has even length. Conversely a finite cycle-free positive support is a union of isolated edges: each leaf edge has capacity $N$, so its other endpoint also has degree one. Thus $B$ is $N$ times a permutation matrix. All of its cell marginals are then point masses and the normalized expectation is one.

## A one-step recurrence for the same sign rule

The induction above can also be run directly on the population size. This version avoids averaging over ordered lists. For $l\ge1$, put $Q=P_{l-1}^{m-1,a-1}$. Then

$$
(2m-l+1) P_l^{m,a}(x)=x(m-a+x)Q(x-1)-(a-x)(m-x)Q(x).
$$

The two leading terms cancel. The coefficient of $x^l$ on the right is $2m-l+1$. Against a test polynomial $F$, the inner product of the right side under $w_{m,a}$ is a positive constant times the inner product of $Q$ with $F(x+1)-F(x)$ under $w_{m-1,a-1}$, by the two identities in property 1. Thus the right side is orthogonal to every polynomial of degree below $l$.

Complete the block partition with an unused block of degree zero if needed. For the first block $A$, write $x=X_A$. Then $m-a+x$ is the number of unselected exterior slots and $m-x$ the number selected. Expand each count as a sum over exterior blocks $i$. The term for $i$ is obtained by fixing one slot of $A$ and one of block $i$ in opposite orientations. Both orientations have the same probability. Removing them leaves a uniform balanced sample of size $m-1$. The resulting local moment is a sum over $i$ of **negative** multiples of the smaller-population moments with the first polynomial replaced by $Q$, block $i$ replaced by $\Delta P_{l_i}^{m,b_i}$, and the other polynomials evaluated as before. More precisely, the coefficient of each such term is

$$
-\frac{a b_i}{2m-l+1}\,\frac{\binom{2m-2}{m-1}}{\binom{2m}{m}}.
$$

The first two degrees fall by one each, by property 1. Each other degree either stays the same or falls by two with a negative coefficient, by property 2. If $q$ of these other degrees fall, the new total is $L-2-2q$ and the coefficient sign is $(-1)^{1+q}$. Induction on $m$ gives exactly $(-1)^{L/2}$ for every surviving term. All formulas also follow by reindexing the counts in the finite binomial sums.
