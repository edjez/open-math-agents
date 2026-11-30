import Erdos64MixedMarks
import Erdos64BipartiteProjection

/-! A cut with enough suppliers of pairs and triples produces a square or a
power-of-two cycle lifted from a smaller graph of minimum degree three. -/

namespace Erdos64WeightedCut
open Finset SimpleGraph
open scoped Classical
universe u

/-- Each ordinary supplier carries weight two and each marked supplier carries
weight one. A total weight of at least twice the receiver count minus one
suffices, regardless of the number of suppliers. -/
theorem weighted_of_smaller {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (apart : ∀ l r, front l ≠ back r) (N : R → Finset L) (D : Finset R) (a : L)
    (two : ∀ r, 2 ≤ (N r).card) (ordinary : ∀ r ∉ D, 3 ≤ (N r).card)
    (edges : ∀ r l, l ∈ N r → G.Adj (front l) (back r))
    (budget : 2 * Fintype.card L + D.card < 2 * Fintype.card R + 2)
    (small : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ H.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_cases square : cycleGraph 4 ⊑ G
  · exact ⟨2, le_rfl, square⟩
  have balance : Fintype.card L ≤ Fintype.card R := by omega
  have three : 3 ≤ Fintype.card L := by
    by_contra! few
    have leftPos := Fintype.card_pos_iff.mpr (show Nonempty L from ⟨a⟩)
    obtain ⟨r₀⟩ : Nonempty R := Fintype.card_pos_iff.mp (by omega)
    have leftTwo := (two r₀).trans (N r₀).card_le_univ
    obtain ⟨x,y,xy⟩ := Fintype.exists_pair_of_one_lt_card (α := L) (by omega)
    obtain ⟨p,q,pq⟩ := Fintype.exists_pair_of_one_lt_card (α := R) (by omega)
    have allEdges (r : R) (l : L) : G.Adj (front l) (back r) := by
      apply edges
      have eq := (N r).eq_univ_of_card (by have := two r; have := (N r).card_le_univ; omega)
      simp [eq]
    exact square (Erdos64Parity.square_of_four (allEdges p x) (allEdges p y).symm
      (allEdges q y) (allEdges q x).symm (front.injective.ne xy) (back.injective.ne pq))
  obtain ⟨pairs, used, within, shape, degrees⟩ :=
    Erdos64MixedMarks.select_weighted_pairs N D a two ordinary budget
  obtain ⟨W, fw, H, _, minimum, less, lift⟩ := Erdos64BipartiteProjection.project_pairs
    G front back apart balance three a pairs used (fun r l h => edges r l (within r h))
    shape degrees square
  obtain ⟨k,hk,cycle⟩ := small W H less (H.le_minDegree_of_forall_le_degree 3 minimum)
  refine ⟨k+1, by omega, ?_⟩
  rw [pow_succ, Nat.mul_comm]
  exact lift (2^k) ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)) cycle

end Erdos64WeightedCut
