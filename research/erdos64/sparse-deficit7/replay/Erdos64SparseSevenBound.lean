import Erdos64SparseSevenCertificate
import Erdos64HighDispersion

namespace Erdos64Sparse

open Finset SimpleGraph
open scoped Classical

/-- A two-degenerate graph with at least fourteen vertices and with no
four- or eight-cycle has edge deficit at least eight. -/
theorem edge_bound_of_low_degree_fourteen (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (large : 14 ≤ Fintype.card V)
    (low : Low G) (noFour : ¬ cycleGraph 4 ⊑ G) (noEight : ¬ cycleGraph 8 ⊑ G) :
    G.edgeFinset.card + 8 ≤ 2*Fintype.card V :=
  edge_bound_of_certificate SevenCertificate.certificate (by decide) _ V G rfl large low noFour noEight

def maxOrderSeven (d : ℕ) : ℕ := if d = 7 then 13 else maxOrder d

theorem order_of_deficit_through_seven (W : Type) [Fintype W] (Q : SimpleGraph W)
    [DecidableRel Q.Adj] (absent : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ Q) (low : Low Q)
    (d : ℕ) (lower : 2 ≤ d) (upper : d ≤ 7) (count : Q.edgeFinset.card + d = 2*Fintype.card W) :
    Fintype.card W ≤ maxOrderSeven d := by
  by_cases small : d ≤ 6
  · have bound := order_of_small_deficit W Q absent low d lower small count
    simpa [maxOrderSeven,show d ≠ 7 by omega] using bound
  have exactDeficit : d = 7 := by omega
  rw [exactDeficit] at count ⊢
  change Fintype.card W ≤ 13
  by_contra! large
  have bound := edge_bound_of_low_degree_fourteen W Q large low
    (absent 2 (by decide)) (absent 3 (by decide))
  omega

/-- In a minimum counterexample of order at least 56, one cubic vertex with
only cubic neighbors suffices for the ten-vertex excess bound. -/
theorem cubic_excess_ten_of_zero_high_neighbor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (minimum : ∀ x, 3 ≤ G.degree x)
    (order : 56 ≤ Fintype.card V)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (nbr : ∀ x, G.degree x = 3 → ∃ y, G.Adj x y ∧ G.degree y = 3)
    (zero : ∃ x, G.degree x = 3 ∧ ∀ y, G.Adj x y → G.degree y ≤ 3)
    (absent : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ K) :
    2*Fintype.card {w : V // 3 < G.degree w} + (∑ w : {w : V // 3 < G.degree w}, (G.degree w.val-4)) + 10 ≤
      (univ.filter (fun w => G.degree w = 3)).card := by
  classical
  obtain ⟨x,hx,neighbors⟩ := zero
  have noHigh : ((G.neighborFinset x).filter (fun v => 3 < G.degree v)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y yh
    obtain ⟨adj,high⟩ := mem_filter.mp yh
    exact (not_lt_of_ge (neighbors y ((G.mem_neighborFinset ..).mp adj))) high
  have positive : 0 < Erdos64HighTriples.zeroHighCubicCount G := by
    apply card_pos.mpr
    exact ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩, by simp [noHigh]⟩⟩
  refine Erdos64HighTriples.cubic_excess_of_packed_cutoff_with_zero_count
    G minimum 4 maxOrderSeven (by omega) ?_ edge nbr absent smaller ?_
  · intro d lower budget
    have bound : d ≤ 7 := by omega
    interval_cases d <;> simp [maxOrderSeven,maxOrder] <;> omega
  · intro W _ Q _ no low d lower budget count
    exact order_of_deficit_through_seven W Q no low d lower (by omega) count

end Erdos64Sparse

#print axioms Erdos64Sparse.edge_bound_of_low_degree_fourteen
#print axioms Erdos64Sparse.cubic_excess_ten_of_zero_high_neighbor
