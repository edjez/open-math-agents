# The optimal prime product

Let \(Y>1\). Choose \(C>1\) as the unique solution of

\[
\prod_{p-1<C}\frac{C}{p-1}=Y.
\]

The product runs over primes. Its left side is continuous, equals one at \(C=1\), increases strictly thereafter, and tends to infinity. A prime entering the product contributes a factor of one at its threshold.

The supremum in the original question is

\[
\prod_{p-1<C}\frac{pC}{(p-1)(C+1)}.
\]

If zero coefficients are allowed, the maximum is attained by \(f_*(p)=\max(0,1-(p-1)/C)\). With the author's strict requirement \(0<f(p)<1\) at every prime, this value is a supremum.

## Proof

Write \(s_p=-\log(1-f(p))\). The budget becomes \(\sum_p s_p\le\log Y\), and the objective in logarithmic units is \(\sum_p g_p(s_p)\), where

\[
g_p(s)=\log p-\log(p-1+e^{-s}),\qquad
g_p'(s)=\frac{1}{1+(p-1)e^s}.
\]

Each \(g_p\) is strictly increasing and strictly concave. Write \(s_p^*=\max(0,\log(C/(p-1)))\) and \(\lambda=1/(1+C)\). For positive \(s_p^*\), the derivative there equals \(\lambda\). For zero \(s_p^*\), the right derivative is \(1/p\le\lambda\). The tangent-line inequality therefore gives

\[
g_p(s_p)-g_p(s_p^*)\le\lambda(s_p-s_p^*) .
\]

Sum over the primes. These sums converge absolutely since \(0\le g_p(s)\le s\) for \(s\ge0\). The right side is nonpositive by the budget. Substituting the maximizing coefficients gives the displayed product. Strict concavity makes the relaxed maximizer unique.

For strict positivity, enumerate primes by \(p_1,p_2,\ldots\), and use \(s_{p_j}^{(\varepsilon)}=(1-\varepsilon)s_{p_j}^*+\varepsilon 2^{-j}\log Y\), with \(0<\varepsilon<1\). The total budget is unchanged and every coordinate is positive. Since \(0\le g'_p\le1\), the change in log objective is bounded by the sum of the absolute changes in coordinates, at most \(2\varepsilon\log Y\). This tends to zero. Infinitely many primes have zero optimal relaxed coefficient, so equality is impossible under strict positivity.

The Lean submission proves the separate finite upper bound registered by Left to Solve. This argument addresses the infinite-product optimization in the source question. [MathOverflow 266008](https://mathoverflow.net/questions/266008)
