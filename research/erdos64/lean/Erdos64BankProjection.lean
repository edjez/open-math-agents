import Erdos64MixedMarks

/-! The two opposite-color terminals of a bounded bipartite bank allow 65 vertices. -/

namespace Erdos64BankProjection
open Finset SimpleGraph
open scoped Classical
universe u

/-- Two degree-two vertices in opposite color classes also admit the order-21 projection. -/
theorem opposite_marks_projection_65 {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (small : Fintype.card V ≤ 65)
    (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (different : C s ≠ C t) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
      Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let V₀ (b : Bool) := {v : V // C v ≠ b}
  let V₁ (b : Bool) := {v : V // C v = b}
  have go (b : Bool) (balance : Fintype.card (V₀ b) ≤ Fintype.card (V₁ b))
      :
      ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
        Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
        ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
    let N (r : V₁ b) : Finset (V₀ b) := univ.filter (fun l => G.Adj l.val r.val)
    let D : Finset (V₁ b) := univ.filter (fun r => r.val = s ∨ r.val = t)
    have deg (r : V₁ b) : (N r).card = G.degree r.val := by
      rw [← G.card_neighborFinset_eq_degree]
      refine card_bij (fun l _ => l.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
      · exact fun l h => (G.mem_neighborFinset ..).mpr (mem_filter.mp h).2.symm
      · intro v hv
        have edge := (G.mem_neighborFinset ..).mp hv
        have other : C v ≠ b := fun e => C.valid edge (r.prop.trans e.symm)
        exact ⟨⟨v, other⟩, mem_filter.mpr ⟨mem_univ _, edge.symm⟩, rfl⟩
    have all2 (r : V₁ b) : 2 ≤ (N r).card := by
      rw [deg]
      by_cases hs : r.val = s
      · exact hs ▸ ds
      by_cases ht : r.val = t
      · exact ht ▸ dt
      exact (by decide : 2 ≤ 3).trans (ordinary _ hs ht)
    have regular (r : V₁ b) (outside : r ∉ D) : 3 ≤ (N r).card := by
      rw [deg]
      apply ordinary <;> intro e <;> exact outside (by simp [D,e])
    have one : D.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro r hr q hq
      rcases (mem_filter.mp hr).2 with hs | ht <;> rcases (mem_filter.mp hq).2 with hs' | ht'
      · exact Subtype.ext (hs.trans hs'.symm)
      · exact (different ((congrArg C hs).symm.trans (r.prop.trans (q.prop.symm.trans (congrArg C ht'))))).elim
      · exact (different ((congrArg C hs').symm.trans (q.prop.trans (r.prop.symm.trans (congrArg C ht))))).elim
      · exact Subtype.ext (ht.trans ht'.symm)
    have sides : Fintype.card (V₁ b) + Fintype.card (V₀ b) = Fintype.card V :=
      (Fintype.card_sum ..).symm.trans (Fintype.card_congr (Equiv.sumCompl (fun v => C v = b)))
    obtain ⟨a⟩ : Nonempty (V₀ b) := by
      by_cases hs : C s = b
      · obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (G.neighborFinset s).card by
          rw [card_neighborFinset_eq_degree]; omega)
        have edge := (G.mem_neighborFinset ..).mp hv
        exact ⟨⟨v, fun e => C.valid edge (hs.trans e.symm)⟩⟩
      · exact ⟨⟨s, hs⟩⟩
    obtain ⟨U, _, amount⟩ := exists_subset_card_eq (s := (univ : Finset (V₁ b)))
      (n := Fintype.card (V₀ b)) (by simpa using balance)
    have hU := (Fintype.card_coe U).trans amount
    let D' : Finset U := univ.filter (fun r => r.val ∈ D)
    have count : D'.card ≤ D.card := by
      apply card_le_card_of_injOn (fun r : U => r.val)
      · exact fun r h => (mem_filter.mp h).2
      · exact fun _ _ _ _ eq => Subtype.ext eq
    obtain ⟨P, ne, sub, shape, degrees⟩ := Erdos64MixedMarks.select_weighted_pairs (fun r : U => N r.val) D' a
      (fun r => all2 r.val) (fun r h => regular r.val (fun hd => h (mem_filter.mpr ⟨mem_univ _,hd⟩)))
      (by omega)
    let front : V₀ b ↪ V := Function.Embedding.subtype _
    let back : U ↪ V := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
    have apart (l : V₀ b) (r : U) : front l ≠ back r :=
      fun h => l.prop ((congrArg C h).trans r.val.prop)
    exact Erdos64MarkedProjection.project_to_21 G front back apart (by omega) a P ne
      (fun r l h => (mem_filter.mp (sub r h)).2) shape degrees no4
  let b := C s
  by_cases lt : Fintype.card (V₀ b) < Fintype.card (V₁ b)
  · exact go b lt.le
  · have h0 : Fintype.card (V₀ (!b)) = Fintype.card (V₁ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    have h1 : Fintype.card (V₁ (!b)) = Fintype.card (V₀ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    exact go (!b) (by omega)

end Erdos64BankProjection
