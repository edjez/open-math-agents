# The Auslander transpose after localization at degree-zero isomorphisms

For the categories and variance in the question, the pointwise left Kan extension into left modules is zero. Passing to the stable category of left modules gives the usual Auslander transpose, up to stable isomorphism. In particular the first Kan extension can fail to be absolute. [Original definitions and questions](https://mathoverflow.net/questions/509802)

## Why the module-valued extension vanishes

Write a complex as \(A=(A_1\xrightarrow{d}A_0)\), and write \(A_i^*=\operatorname{Hom}_R(A_i,R)\). Its transpose is \(T(A)=A_1^*/\operatorname{im}(d^*)\). The localization is equivalent to the category of finitely presented right modules via \(H_0\). Indeed \(A\to(0\to H_0A)\) is natural and becomes invertible in the localization, and \(H_0(0\to M)=M\).

Fix a right module \(M\) in this category and a cocone for the pointwise Kan extension at \(M\). Its objects are pairs \((A,u:M\to H_0A)\). For any \(a:A_1\to R\), there are two chain maps from \(A\) to \(B=(R\to0)\), with degree-one components \(a\) and zero. They induce the same map on \(H_0\), so their opposites are parallel arrows from \((B,0)\) to \((A,u)\) in the comma category.

Under \(T\), one map sends the class of \(\mathrm{id}_R\) to \([a]\), and the other sends it to zero. The cocone map out of \(T(A)\) must therefore kill \([a]\). Every class has this form. All cocone legs vanish, and the zero module has the required universal property.

The [Lean proof](ordinary-kan.lean) establishes the pointwise universal property in greater generality. For any contravariant functor preserving zero morphisms, take the cokernel after applying it to an arrow. The two comparison squares with degree-one components identity and zero and common degree-zero component zero induce the same map on cokernels. The induced maps on the transformed arrow have different effects: their composites with the cokernel projection are the projection and zero. Every cocone leg therefore vanishes. This argument applies to the module dual over an arbitrary ring.

## Why the stable target gives the transpose

Let \(Q\) be the quotient of the category of left modules by maps factoring through projectives. For each finitely presented right module \(M\), choose a finite projective presentation \(P_1\to P_0\to M\to0\). Write \(P=P(M)\) for the two-term complex. The candidate value is \(QT(P)\).

Given \((A,u)\), lift \(u:M\to H_0A\) to a chain map \(s:P\to A\). Projectivity first lifts \(P_0\to H_0A\) to \(A_0\), then lifts the resulting map from \(P_1\) through \(A_1\twoheadrightarrow\operatorname{im} d_A\). The map \(QT(s):QT(A)\to QT(P)\) is independent of the lift. To see this, write \(e=s-s'\) for two choices. Lift \(e_0\) to \(h:P_0\to A_1\) with \(d_Ah=e_0\). Then \(b=e_1-hd_P\) takes values in \(\ker d_A\). On dualizing, the term involving \(h d_P\) vanishes in \(T(P)\). The remaining difference factors as

\[
T(A)\longrightarrow P_1^*\longrightarrow T(P),\qquad
[\lambda]\longmapsto\lambda b\longmapsto[\lambda b].
\]

The first map is well defined because \(d_A b=0\), and \(P_1^*\) is a finite projective left module. This proves independence in the stable category and compatibility with composition. It also proves independence of the chosen presentation by lifting identities both ways.

These maps form a cocone. At \((P,\mathrm{id}_M)\) its leg is the identity. Every other cocone is determined by its leg at that object, since any chosen lift gives an arrow \((A,u)\to(P,\mathrm{id}_M)\) in the comma category. The factorization through that leg also proves existence. This argument uses only equalities of stable morphisms and an identity leg, so it survives postcomposition by any functor.

## A ring detecting failure of absoluteness

Take \(R=k[\varepsilon]/(\varepsilon^2)\) for a field \(k\) and \(M=R/(\varepsilon)\). Multiplication by \(\varepsilon\) gives a finite free presentation, so its transpose is \(R/(\varepsilon)\). This is nonprojective. A section of \(R\to R/(\varepsilon)\) would have to send \(1\) to an element congruent to \(1\) modulo \(\varepsilon\) and annihilated by \(\varepsilon\), which is impossible. Consequently its identity does not factor through a projective, and the transpose is nonzero in the stable category. The quotient functor \(Q\) sends the module-valued extension to zero, although the Kan extension of \(QT\) is nonzero at \(M\). This disproves absoluteness in general.

The ring \(\mathbb Z/4\mathbb Z\) gives the same obstruction. Multiplication by two presents the residue module over this ring and is its own transpose in rank one. The [Lean verification](nonsplit-quotient.lean) identifies the image with the kernel of the quotient to \(\mathbb Z/2\mathbb Z\) and shows that the quotient has no additive section. Hence this residue module is nonprojective.
