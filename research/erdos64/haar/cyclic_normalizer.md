# Power-of-two cycles in three-shift Haar graphs

Let $G$ be a finite group and $1,u,v$ distinct. Give $G\times\{-,+\}$ the edges $g^-\sim g^+, (gu)^+, (gv)^+$. If $v$ commutes with $c=uvu^{-1}$, the graph contains a simple cycle of length 4, 8, or 16. The cyclic-normalizer case follows because every power of $v$ commutes with $v$. This is a subfamily of [Erdős Problem 64](https://www.erdosproblems.com/64).

For three arbitrary distinct shifts, suppose that two lie in the same coset of an abelian normal subgroup $N$. Right-multiply all three shifts by the inverse of one of those two, which is a relabeling on the right shore. Then the other shift becomes $v\in N$. Normality puts $uvu^{-1}$ in $N$, so it commutes with $v$. In particular, every three-shift Haar graph on a group with an abelian subgroup of index two has a 4-, 8-, or 16-cycle. The subgroup is normal and the three shifts occupy just two cosets. This includes every finite group with a cyclic subgroup of index two.

The four-cell matching theorem handles the case where $u$ and $v$ commute. If $v$ has order two, the identity and $v$-matchings give a 4-cycle. For the remaining cases write $m=\operatorname{ord}(v)\ge3$. When $c=v^q$, put $L_i=v^i$ and $H_i=v^iu$ with indices in $\mathbb Z/m\mathbb Z$. The identity edges preserve the label, the $u$-edges include $L_i^-H_i^+$, and the $v$-edges include $L_i^-L_{i+1}^+$ and $H_i^-H_{i+q}^+$. The two rows are disjoint because otherwise $u$ would be a power of $v$ and commute with it. The cases $c=1$ and $c=v$ would contradict $v\ne1$ and noncommutation, respectively. [Four-cell matching theorem](Erdos64Rectangle.lean)

## Multipliers 2 and −2

For $q=2$, use

$$
L_0^-\to H_0^+\to H_0^-\to H_2^+\to L_2^-\to L_2^+\to L_1^-\to L_1^+\to L_0^-.
$$

For $q=-2$, use

$$
L_0^-\to H_0^+\to H_0^-\to H_{-2}^+\to L_{-2}^-\to L_{-1}^+\to L_{-1}^-\to L_0^+\to L_0^-.
$$

The three $L$ subscripts $0,1,2$, or $0,-1,-2$, are distinct modulo $m$. Both lists are simple 8-cycles. The first list also has a [Lean-verified pointwise version](Erdos64Conjugation.lean). For arbitrary matching maps $1,U,V$ on an index set, the single equation $U(V(V(x)))=V(U(x))$ already suffices for a 4- or 8-cycle.

## Conjugates outside $\{1,v,v^{-1},v^2,v^{-2}\}$

Use $L_i=v^i$ and $L_i'=cv^i$ for $0\le i\le2$. Set $H_i=L_i u$ and $H_i'=L_i' u$. The edges $H_i^- (H_i')^+$ follow from $uv=cu$ and $vc=cv$. The edges within each lower interval follow from right multiplication by $v$. The cycle is

$$
\begin{aligned}
L_0^- &\to L_1^+\to L_1^-\to L_2^+\to L_2^-\to H_2^+\to H_2^-\to (H_2')^+\
     &\to (L_2')^-\to (L_2')^+\to (L_1')^-\to (L_1')^+\to (L_0')^-\to (H_0')^+\to H_0^-\to H_0^+\to L_0^-.
\end{aligned}
$$

The lower intervals have disjoint labels because $cv^i=v^j$ would give $c=v^{j-i}$ with $|j-i|\le2$. Within an interval the labels are distinct because $m\ge3$. The upper labels are their right translates by $u$. A lower label cannot equal an upper label because every lower label commutes with $v$ and a collision would write $u$ as the quotient of two such labels. Thus the 16 vertices before the return are distinct.

## Inversion

It remains to take $q=-1$. Let $r$ be the order of the coset of $u$ in $\langle u,v\rangle/\langle v\rangle$. The integer $r$ is even, since conjugation by $u$ is inversion on $\langle v\rangle$ and conjugation by $u^r\in\langle v\rangle$ fixes it. If $r=2$, the element $u^2$ lies in $\langle v\rangle$, and inversion fixes it because it commutes with $u$. So $u^4=1$. Alternating the identity and $u$-matchings gives a simple cycle twice the order of $u$, hence of length 4 or 8.

If $r\ge4$, write $(i,j)=v^iu^j$ for $0\le i\le2$ and $0\le j\le3$. These 12 labels are distinct by the orders of $v$ and the coset of $u$. The $u$-edge goes from $(i,j)^-$ to $(i,j+1)^+$, and the $v$-edge from $(i,j)^-$ to $(i+(-1)^j,j)^+$. The cycle is

$$
\begin{aligned}
(0,0)^- &\to (1,0)^+ \to (1,0)^- \to (2,0)^+ \to (2,0)^- \to (2,1)^+ \to (2,1)^- \to (2,2)^+\
&\to (2,2)^- \to (2,3)^+ \to (2,3)^- \to (1,3)^+ \to (1,2)^- \to (1,2)^+ \to (1,1)^- \to (0,1)^+ \to (0,0)^-.
\end{aligned}
$$

The labels on each side of the bipartition are distinct along the listed 16 vertices, completing the proof.

## Verification and prior overlap

`Erdos64Conjugation.ofCommutingConjugate` formalizes the all-order theorem, including the commuting and inversion cases. The same file proves `ofAbelianNormalCoalescence`, `ofAbelianIndexTwo`, and `ofCyclicIndexTwo` for arbitrary three distinct shifts. `ofLocalRelation` proves the pointwise doubling criterion independently of group multiplication. Lean 4.33.1 accepts these results with `propext`, `Classical.choice`, and `Quot.sound`. [Lean source](Erdos64Conjugation.lean) · [Replay log](cyclic_normalizer.log)

`HaarOddRectangle.regular_right` already gives 8- or 16-cycles in odd-order groups when a noncommuting shift commutes with its conjugate by the other shift. The all-order theorem extends that same hypothesis to even-order groups. The odd-order regular-group reduction is discussed in #124918. The later proof of the repeated-coset commuting-conjugate leaf is already present in the official tree. [Existing odd-order result](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R2.H1.R1.lean) · [Odd-order PR #124918](https://github.com/lefttosolve2/open-math-agents/pull/124918)

The independent Python replay checks the noncommuting templates on all admissible metacyclic presentations $v^m=1$, $u^r=v^s$, $uvu^{-1}=v^q$ in the ranges $3\le m\le50$, $2\le r\le24$. It checks adjacency, cycle length, and vertex uniqueness on 10,026 presentations. [Replay](check_cyclic_normalizer.py)
