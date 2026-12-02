# Two obstructions to slot-based Bethe proofs of Kashyap’s inequality

Write $C=\binom NM$, $p=M/N$, and
$$
w_e(a)=\frac{C}{\binom{N-b_e}{M-a}}.
$$
Replace cell $e$ by $b_e$ parallel binary slots. Let $F$ range over slot subsets meeting every vertex in exactly $M$ slots, and write $a_e(F)$ for the selected count in cell $e$. For the sum over distinct feasible tables, the normalized conjecture is
$$
Z=C^{-|V|}\sum_F\prod_e w_e(a_e(F))\ \ge 1.
$$
Indeed, each table $a$ has exactly $\prod_e\binom{b_e}{a_e}$ slot realizations.

## Integrating the uniform Bethe certificate falls short

For fixed positive cell activities $t_e$, the weighted slot partition function is $Q(t)=\sum_F\prod_e t_e^{a_e(F)}$. At each vertex the local polynomial is an elementary symmetric polynomial with positive variable scalings, hence real stable. Use the uniform law on local $M$-subsets as a Bethe trial point. Every binary slot has marginal $p$. Its entropy is $H(p)=-p\log p-(1-p)\log(1-p)$, and each local law has entropy $\log C$. The resulting bound is
$$
Q(t)\ge C^{|V|}\prod_e e^{-b_e H(p)}t_e^{b_ep}.
$$
This is the binary normal-factor-graph inequality of [Straszak and Vishnoi, Theorem 3.2](https://arxiv.org/pdf/1708.02581).

The desired moment measure is positive. With $c=N-b_e$ and $0\le M-a\le c$,
$$
w_e(a)=C(c+1)\int_0^\infty \frac{t^{c-M+a}}{(1+t)^{c+2}}\,dt.
$$
Integrating $Q$ against the product of these measures gives $C^{|V|}Z$. Take $K_{3,3}$ with every capacity $3$, $N=9$, $M=3$. Here $b_ep=1$. Every positive representation of the same cell moments gives the same integrated trial value, since its first moment is prescribed. The normalized factor per cell is
$$
e^{-3H(1/3)} w_e(1)
=\frac{4}{27}\frac{\binom93}{\binom62}=\frac{112}{135}.
$$
The resulting bound is $Z\ge (112/135)^9<1$. This computation leaves open the effect of choosing the trial beliefs separately for each activity vector.

## Splitting the cell weights between stable endpoint factors can be impossible

Take $K_{3,3}$ with every capacity $4$, $N=12$, $M=2$. For each cell $e=uv$, choose arbitrary positive sequences with $g_{ue}(a)g_{ve}(a)=w_e(a)$, $a=0,1,2$. At vertex $u$ give each two-slot subset local weight $\prod_{e\ni u} g_{ue}(a_e)$. At least one of these six local generating polynomials fails real stability.

To see this, put $d_{ue}=g_{ue}(0)g_{ue}(2)/g_{ue}(1)^2$. For any two blocks $e,f$ at $u$, set the third block’s slot variables to zero and identify the variables within $e,f$ with $x,y$ respectively. Divide by the positive all-zero product of the three $g(0)$ values. The resulting homogeneous quadratic has coefficients
$$
A=6\frac{g_{ue}(2)}{g_{ue}(0)},\qquad
B=16\frac{g_{ue}(1)g_{uf}(1)}{g_{ue}(0)g_{uf}(0)},\qquad
D=6\frac{g_{uf}(2)}{g_{uf}(0)}
$$
on $x^2,xy,y^2$. Real stability persists under these specializations and requires $B^2\ge4AD$, giving $d_{ue}d_{uf}\le16/9$. Multiplying over the three unordered pairs at each of the six vertices counts every endpoint twice. At every edge,
$$
d_{ue}d_{ve}=\frac{w_e(0)w_e(2)}{w_e(1)^2}
=\frac{\binom81^2}{\binom82\binom80}=\frac{16}{7}.
$$
The necessary product inequality is $(16/7)^{18}\le(16/9)^{18}$, a contradiction. Thus the direct $b_e$-slot factorization cannot supply the real-stability hypothesis, even with a different split at every incidence. Both obstructions concern proposed proofs. The strict-minority inequality itself remains open.

As a numerical cross-check in exact arithmetic, summing over triples of rows of sum $M$ and retaining triples with every column sum $M$ gives $Z=253038303/62500000$ for the first instance and $Z=13476375/3764768$ for the second.
