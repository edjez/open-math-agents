import Mathlib

/-! A bipartite graph of minimum degree three admits a cut in which the larger
side supplies three distinct neighbors for each of its vertices. -/

namespace Erdos64Majority

open SimpleGraph Finset
open scoped Classical

universe u

/-- Three neighbors across a specified cut, retaining the embedding in the
opposite side so that different indices always give different vertices. -/
theorem triple_across_cut {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Set V) (r : A) (degree : 3 ≤ G.degree r.val)
    (cross : ∀ w, G.Adj r.val w → w ∉ A) :
    ∃ e : Fin 3 ↪ {w : V // w ∉ A}, ∀ i, G.Adj (e i).val r.val := by
  classical
  obtain ⟨T, within, three⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (G.neighborFinset r.val).card by simpa using degree)
  have count : Fintype.card T = 3 := (Fintype.card_coe T).trans three
  let index : Fin 3 ≃ T := (Fintype.equivFinOfCardEq count).symm
  have incident (i : Fin 3) : G.Adj r.val (index i).val :=
    (G.mem_neighborFinset ..).mp (within (index i).prop)
  refine ⟨⟨fun i => ⟨(index i).val, cross _ (incident i)⟩, ?_⟩, fun i => (incident i).symm⟩
  intro i j eq
  exact index.injective (Subtype.ext (congrArg (fun w : {v : V // v ∉ A} => w.val) eq))

/-- The larger color class supplies triples into its complement. -/
theorem exists_majority_triples {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bip : G.IsBipartite)
    (minimum : ∀ v, 3 ≤ G.degree v) :
    ∃ A : Set V, Fintype.card {v : V // v ∉ A} ≤ Fintype.card A ∧
      3 ≤ Fintype.card {v : V // v ∉ A} ∧
      ∃ triples : A → (Fin 3 ↪ {v : V // v ∉ A}),
        ∀ r i, G.Adj (triples r i).val r.val := by
  classical
  let C : G.Coloring Bool := bip.toColoring (by simp)
  have chooseSide (b : Bool) (hsize :
      Fintype.card {v : V // C v ≠ b} ≤ Fintype.card {v : V // C v = b}) :
      ∃ A : Set V, Fintype.card {v : V // v ∉ A} ≤ Fintype.card A ∧
        3 ≤ Fintype.card {v : V // v ∉ A} ∧
        ∃ triples : A → (Fin 3 ↪ {v : V // v ∉ A}),
          ∀ r i, G.Adj (triples r i).val r.val := by
    let A : Set V := {v | C v = b}
    have leftEq : Fintype.card {v : V // v ∉ A} = Fintype.card {v : V // C v ≠ b} :=
      Fintype.card_congr (Equiv.refl _)
    have rightEq : Fintype.card A = Fintype.card {v : V // C v = b} :=
      Fintype.card_congr (Equiv.refl _)
    have balance : Fintype.card {v : V // v ∉ A} ≤ Fintype.card A := by
      rw [leftEq,rightEq]
      exact hsize
    have nonempty : Nonempty A := by
      have order : Fintype.card A + Fintype.card {v : V // v ∉ A} = Fintype.card V :=
        (Fintype.card_sum ..).symm.trans (Fintype.card_congr (Equiv.sumCompl (fun v : V => v ∈ A)))
      have positive := Fintype.card_pos (α := V)
      exact Fintype.card_pos_iff.mp (by omega)
    have shapes (r : A) := triple_across_cut G A r (minimum r.val) (by
      intro w edge hw
      exact C.valid edge (r.prop.trans hw.symm))
    choose triples adj using shapes
    obtain ⟨r⟩ := nonempty
    refine ⟨A,?_,?_,triples,adj⟩
    · simpa only [← Nat.card_eq_fintype_card] using balance
    · simpa using Fintype.card_le_of_injective _ (triples r).injective
  by_cases h : Fintype.card {v : V // C v ≠ false} ≤ Fintype.card {v : V // C v = false}
  · exact chooseSide false h
  · apply chooseSide true
    simpa only [Bool.not_eq_true, Bool.not_eq_false] using (Nat.le_of_not_ge h)

end Erdos64Majority
