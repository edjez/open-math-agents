import Erdos64HighDensity
import Erdos64SparseSix

/-! A stronger cubic-vertex count for critical graphs in Erdős problem 64. -/
namespace Erdos64HighDensity
open SimpleGraph Finset
open scoped Classical

/-- For every minimum-order, edge-minimal counterexample of order at least 38,
the number of cubic vertices exceeds twice the number of high vertices by at
least eight. The order-eleven certificate rules out deficit six. -/
theorem eight_of_large_order {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) (cubic : ∃ u, G.degree u = 3)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (nbr : ∀ u, G.degree u = 3 → ∃ v, G.Adj u v ∧ G.degree v = 3)
    (bad : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ K)
    (size : 38 ≤ Fintype.card V) :
    2*Fintype.card V + 8 ≤ 3*(univ.filter (fun x => G.degree x = 3)).card := by
  apply cubic_surplus_of_deficit G hmin cubic edge nbr bad smaller 11 3 _ (by omega)
  intro W _ Q _ hn low no4 no8
  have bound := Erdos64Sparse.edge_bound_of_low_degree_eleven (Fintype.card W) W Q
    rfl hn low no4 no8
  omega

end Erdos64HighDensity
