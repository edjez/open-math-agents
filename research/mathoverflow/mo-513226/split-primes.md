# Split Jacobians at primes of good reduction

Let \(C/\mathbb Q\) be smooth, projective and geometrically connected of genus \(g\). Interpret isogeny over the residue field \(\mathbb F_p\). Write \(P_p(T)\) for the degree-\(2g\) characteristic polynomial of Frobenius on the Jacobian at a good prime \(p\). The counts of \(C(\mathbb F_{p^r})\) for \(1\le r\le g\) determine this polynomial by Newton's identities and the functional equation. [Original question](https://mathoverflow.net/questions/513226)

The Jacobian splits up to isogeny over \(\mathbb F_p\) precisely when
\[
P_p(T)=\prod_{i=1}^g(T^2-t_iT+p)
\]
for traces \(t_i\) realized by elliptic curves over \(\mathbb F_p\). Necessity follows from the product decomposition. Conversely, take one elliptic curve with each indicated trace. Their product has the same Frobenius polynomial, so Tate's theorem gives the isogeny. For \(p>3\), the Jacobian is isogenous to the power of a single supersingular elliptic curve precisely when \(P_p(T)=(T^2+p)^g\). Indeed the supersingular elliptic traces are divisible by \(p\), and the Hasse bound then forces trace zero. Supersingular curves with trace zero exist over every such prime field. [Tate, Endomorphisms of abelian varieties over finite fields](https://pazuki.perso.math.cnrs.fr/index_fichiers/Tate66.pdf) · [Waterhouse, Abelian varieties over finite fields, Theorem 4.1](https://www.numdam.org/item/ASENS_1969_4_2_4_521_0/)

## A fixed genus-two curve with unbounded primes of both kinds

Take the smooth projective model of \(C:y^2=x^6+1\) and the elliptic curve \(E:v^2=u^3+1\). Both have good reduction for \(p>3\). The two maps from \(C\) to \(E\) on affine charts are
\[
 (x,y)\longmapsto(x^2,y),\qquad (x,y)\longmapsto(x^{-2},y/x^3).
\]
They extend to the smooth projective curves. The pullbacks of \(du/v\) are \(2x\,dx/y\) and \(-2\,dx/y\), a basis of the regular differentials on \(C\). Hence the induced homomorphism \(\mathrm{Jac}(C)\to E^2\) has invertible differential and is an isogeny, over \(\mathbb Q\) and at each \(p>3\). Thus **every prime \(p>3\)** gives a split Jacobian for this single curve.

For \(p\equiv2\pmod3\), cubing permutes \(\mathbb F_p\). Each ordinate \(v\) determines exactly one abscissa satisfying \(u^3=v^2-1\). Counting the point at infinity gives \(\#E(\mathbb F_p)=p+1\), hence trace zero. For \(p\equiv1\pmod3\), the point \((0,1)\) has order three: its tangent \(v=1\) has intersection multiplicity three there. Thus \(3\mid\#E(\mathbb F_p)\), whereas \(3\nmid p+1\). The trace is nonzero. Consequently **exactly the primes \(p>3\) congruent to 2 modulo 3** give a supersingular elliptic power in this example. The [Lean proof](point-count.lean) checks the equivalence for every prime above three using the projective point group and the affine bijection. There are infinitely many such primes: if their finite list includes 2, any prime divisor congruent to 2 modulo 3 of three times their product minus one gives another.

The Frobenius test applies to each individual curve. The genus-two example rules out any general assertion that the eligible primes for a fixed curve are bounded.
