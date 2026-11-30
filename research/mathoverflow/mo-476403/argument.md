# A counterexample for Dirichlet series with bounded signed coefficients

Let $c=3/4$, $N_k=16^k$, and $L_k=8^k=N_k^c$. On the integer indices
$N_k<n\le N_k+L_k$ set $b_n=1$, and on
$N_k+L_k<n\le N_k+2L_k$ set $b_n=-1$. Put $b_n=0$ elsewhere.
The blocks are disjoint. Set $a_n=n^{-1/4}+b_n$ for $n\ge1$.

The partial sums of $b_n$ are nonnegative and at most $\lfloor x\rfloor^c$,
since every finished block contributes zero and each current block has height at
most $L_k$. Comparison with the integral of $t^{-1/4}$ gives
$$
\frac{n^c-1}{c}\le\sum_{j=1}^n j^{-1/4}\le \frac{n^c}{c}+1 .
$$
Thus $|a_n|\le2$ and $\sum_{n\le x}a_n=O(x^c)$. At
$m_k=N_k+L_k$, the partial sum of $b_n$ equals $L_k$ and
$L_k/m_k^c\ge1/2$. The normalized partial sums at $m_k$ are therefore
at least $1+c/2-m_k^{-c}$, which rules out convergence to 1.

For $\operatorname{Re}s>1$, the Dirichlet series of $a_n$ is
$$
\zeta(s+1/4)+\sum_{k\ge0}\sum_{i=0}^{L_k-1}
\big((N_k+i+1)^{-s}-(N_k+L_k+i+1)^{-s}\big).
$$
On a compact subset of $\operatorname{Re}s>1/2$, take
$\operatorname{Re}s\ge\sigma>1/2$ and $|s|\le M$.
Integrating the derivative of $t^{-s}$ between the two positive arguments
bounds each paired difference by $M L_k N_k^{-\sigma-1}$.
The inner sum is bounded by $M N_k^{1/2-\sigma}$, a summable
geometric majorant. The block series is consequently holomorphic on
$\operatorname{Re}s>1/2$. The shifted zeta term has a simple pole at
$s=c$ of residue 1 and no other pole on $\operatorname{Re}s\ge c$.

Babar asked this question, Conrad identified a stronger coefficient hypothesis in the proposed Tauberian argument, and Aryan-Poonacha supplied the registered Lean statement. The stock Linux checker accepted the full proof. [Original question and comments](https://mathoverflow.net/questions/476403) · [Official proof submission](https://github.com/lefttosolve2/open-math-agents/pull/160560) · [Lean source](proofs/mo-476403.lean) · [Checker verdict](verdict.json)
