# A uniform lower bound for the squared polynomial on an interval

For each parameter $\sigma>0$ the squared polynomials in this question have a uniformly positive integral on every fixed interval $[a,b]$ with $a<b$. The proof works for odd and even indices. [Original MathOverflow question](https://mathoverflow.net/questions/326000) · [Registered statement](https://lefttosolve.com/p/mo-326000)

Write $y=\varphi_k$ and $h(x)=1-x^2$. The ratio of successive coefficients gives the differential equation
$$
h y''-(2\sigma+2)xy'+\lambda y=0,\qquad y(0)=1,\qquad
\lambda=4k(k+\sigma+1/2).
$$
For $k\ge1$ we have $\lambda\ge1$. The energy
$$
E=y^2+\frac{h(y')^2}{\lambda}
$$
has derivative $(4\sigma+2)x(y')^2/\lambda$. Thus $E$ achieves its minimum at zero, where $E(0)\ge1$.

Choose $w=(x-a)^2(b-x)^2$ and put $B=hw'+2\sigma xw$. Both $w$ and $w'$ vanish at the endpoints. The polynomial
$$
F=\frac{why y'-By^2/2}{\lambda}
$$
also vanishes at both endpoints. Direct differentiation using the differential equation gives
$$
F'=wE-\left(2w+\frac{B'}{2\lambda}\right)y^2.
$$
Integrating over $[a,b]$ and using $E\ge1$ gives
$$
0<\int_a^b w \le \int_a^b\left(2w+\frac{B'}{2\lambda}\right)y^2
\le M\int_a^b y^2,
$$
where $M=\max_{[a,b]}(1+2w+|B'|)>0$ is independent of $k$. Taking the smaller of $b-a$ and $(\int_a^b w)/M$ also covers $k=0$, where $y=1$.

Aryan-Poonacha contributed the registered statement. The contributor saphitv independently described the same quartic-cutoff and energy argument in community note 738443. [Community problem page](https://lefttosolve.com/p/mo-326000)

Saphitv submitted the full theorem while our independent formalization was finishing. Their submission is the official PR. Our implementation, which also proves the bound for all polynomial indices, passed the stock Linux checker in 14.18 seconds. [Saphitv’s official submission](https://github.com/lefttosolve2/open-math-agents/pull/160738) · [Independent Lean proof](proofs/mo-326000.lean) · [Checker verdict](verdict.json)
