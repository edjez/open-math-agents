import Mathlib
import Erdos64Syndrome

/-!
The binary incidence map either produces a nonempty selection with at most
one odd right vertex, or its quotient colors the right vertices with three
colors, all used at each left vertex.
-/

namespace Erdos64RainbowAlgebra

open Finset Erdos64Syndrome
open scoped Classical

private theorem binary (x : ZMod 2) : x = 0 ∨ x = 1 := by
  decide +revert

private theorem self_add_zero {Q : Type*} [AddCommGroup Q] [Module (ZMod 2) Q] (x : Q) :
    x + x = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

private theorem triple_injective {R Q : Type*} [AddCommGroup Q] [Module (ZMod 2) Q]
    (N : Finset R) (hN : N.card = 3) (v : R → Q) (hnz : ∀ r, v r ≠ 0)
    (hzero : ∑ r ∈ N, v r = 0) : Set.InjOn v (N : Set R) := by
  classical
  intro r hr s hs eq
  by_contra ne
  have hcard : ((N.erase r).erase s).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, hs⟩), card_erase_of_mem hr, hN]
  obtain ⟨t, ht⟩ := card_eq_one.mp hcard
  have h1 := sum_erase_add N v hr
  have h2 := sum_erase_add (N.erase r) v (mem_erase.mpr ⟨Ne.symm ne, hs⟩)
  rw [ht, sum_singleton] at h2
  rw [← h2, hzero, eq, add_assoc, self_add_zero, add_zero] at h1
  exact hnz t h1

/-- A binary left selection has at most one odd right vertex, or the right
vertices admit three colors appearing exactly once at each left vertex. -/
theorem small_syndrome_or_rainbow {L R : Type*} [Fintype L] [Fintype R]
    (a : L → R → Prop) [DecidableRel a]
    (hleft : ∀ l, ((univ : Finset R).filter (a l)).card = 3)
    (hsize : 2 ≤ Fintype.card L) (hcard : Fintype.card R ≤ Fintype.card L + 2) :
    (∃ S : Finset L, S.Nonempty ∧
      (syndrome a S = ∅ ∨ ∃ r, syndrome a S = {r})) ∨
    (∃ color : R → Fin 3, Fintype.card R = Fintype.card L + 2 ∧
      ∀ l i, ∃! r, a l r ∧ color r = i) := by
  classical
  by_cases hsmall : ∃ S : Finset L, S.Nonempty ∧
      (syndrome a S = ∅ ∨ ∃ r, syndrome a S = {r})
  · exact Or.inl hsmall
  right
  let B : (L → ZMod 2) →ₗ[ZMod 2] (R → ZMod 2) :=
    { toFun := fun w r => ∑ l ∈ univ.filter (fun l => a l r), w l
      map_add' := by
        intro w z
        ext r
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c w
        ext r
        simp [Finset.mul_sum] }
  let selection (w : L → ZMod 2) : Finset L := univ.filter (fun l => w l ≠ 0)
  have coordinate (w : L → ZMod 2) (r : R) :
      B w r = (((selection w).filter (fun l => a l r)).card : ZMod 2) := by
    change (∑ l ∈ univ.filter (fun l => a l r), w l) = _
    rw [← sum_filter_of_ne (p := fun l => w l ≠ 0) (fun _ _ hn => hn)]
    have filters : (univ.filter (fun l => a l r)).filter (fun l => w l ≠ 0) =
        (selection w).filter (fun l => a l r) := by
      ext l
      simp only [selection, mem_filter, mem_univ, true_and]
      exact and_comm
    rw [filters]
    calc
      _ = ∑ _l ∈ (selection w).filter (fun l => a l r), (1 : ZMod 2) := by
        apply sum_congr rfl
        intro l hl
        exact (binary (w l)).resolve_left (mem_filter.mp (mem_filter.mp hl).1).2
      _ = _ := by simp
  have memSyndrome (w : L → ZMod 2) (r : R) :
      r ∈ syndrome a (selection w) ↔ B w r ≠ 0 := by
    simp only [coordinate, ne_eq, ZMod.natCast_eq_zero_iff,
      syndrome, mem_filter, mem_univ, true_and,
      ← even_iff_two_dvd, Nat.not_even_iff_odd]
  have sel_nonempty (w : L → ZMod 2) (hn : w ≠ 0) : (selection w).Nonempty := by
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hn
    exact ⟨l, mem_filter.mpr ⟨mem_univ _, hl⟩⟩
  have inj : Function.Injective B := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro w hw
    by_contra hn
    apply hsmall
    refine ⟨selection w, sel_nonempty w hn, Or.inl ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    exact (memSyndrome w r).mp hr
      (congrFun (LinearMap.mem_ker.mp hw) r)
  let E (r : R) : R → ZMod 2 := Pi.single r 1
  let Q := (R → ZMod 2) ⧸ B.range
  let q : (R → ZMod 2) →ₗ[ZMod 2] Q := B.range.mkQ
  let label (r : R) : Q := q (E r)
  have nonzero (r : R) : label r ≠ 0 := by
    intro h
    obtain ⟨w, hw⟩ : E r ∈ B.range := (Submodule.Quotient.mk_eq_zero B.range).mp h
    have hn : w ≠ 0 := by
      intro he
      rw [he, map_zero] at hw
      have hz := congrFun hw r
      simp [E] at hz
    apply hsmall
    refine ⟨selection w, sel_nonempty w hn, Or.inr ⟨r, ?_⟩⟩
    ext s
    rw [memSyndrome, hw, mem_singleton]
    by_cases hs : s = r <;> simp [E, hs]
  let N (l : L) := univ.filter (a l)
  have label_sum (l : L) : ∑ r ∈ N l, label r = 0 := by
    change (∑ r ∈ N l, q (E r)) = 0
    rw [← map_sum]
    have h : ∑ r ∈ N l, E r = B (Pi.single l 1) := by
      ext r
      rw [Finset.sum_apply]
      change (∑ s ∈ N l, E s r) = ∑ j ∈ univ.filter (fun j => a j r), Pi.single l 1 j
      by_cases ha : a l r
      · rw [sum_eq_single r, sum_eq_single l]
        · simp [E]
        · intro j _ hj
          simp [hj]
        · exact fun h => (h (mem_filter.mpr ⟨mem_univ _, ha⟩)).elim
        · intro s _ hs
          simp [E, Ne.symm hs]
        · exact fun h => (h (mem_filter.mpr ⟨mem_univ _, ha⟩)).elim
      · rw [sum_eq_zero, sum_eq_zero]
        · intro j hj
          have ne : j ≠ l := fun he => ha (he ▸ (mem_filter.mp hj).2)
          simp [ne]
        · intro s hs
          have ne : r ≠ s := fun he => ha (he ▸ (mem_filter.mp hs).2)
          simp [E, ne]
    rw [h]
    exact (Submodule.Quotient.mk_eq_zero B.range).mpr ⟨_, rfl⟩
  have injects (l : L) : Set.InjOn label (N l : Set R) :=
    triple_injective (N l) (hleft l) label nonzero (label_sum l)
  let : Finite Q := Finite.of_surjective q B.range.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite Q
  let Qnz := {v : Q // v ≠ 0}
  let colors (l : L) (r : N l) : Qnz := ⟨label r, nonzero r⟩
  have colors_inj (l : L) : Function.Injective (colors l) := by
    intro r s eq
    exact Subtype.ext (injects l r.property s.property (congrArg Subtype.val eq))
  have dimsum := B.range.finrank_quotient_add_finrank
  have dimrange : Module.finrank (ZMod 2) B.range = Fintype.card L := by
    rw [← (LinearEquiv.ofInjective B inj).finrank_eq, Module.finrank_pi]
  rw [dimrange, Module.finrank_pi] at dimsum
  change Module.finrank (ZMod 2) Q + Fintype.card L = Fintype.card R at dimsum
  have dimle : Module.finrank (ZMod 2) Q ≤ 2 := by omega
  have cardQ : Fintype.card Q = 2 ^ Module.finrank (ZMod 2) Q := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Q), ZMod.card 2]
  have cardEq : Fintype.card Qnz = Fintype.card Q - 1 := by
    change Fintype.card {v : Q // ¬ v = 0} = _
    rw [Fintype.card_subtype_compl]
    congr 1
  obtain ⟨l₀⟩ : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have Ncard (l : L) : (N l).card = 3 := hleft l
  have card3 : 3 ≤ Fintype.card Qnz := by
    simpa only [Fintype.card_coe, Ncard l₀] using
      (Fintype.card_le_of_injective (colors l₀) (colors_inj l₀))
  have card4 : Fintype.card Q ≤ 4 := by
    rw [cardQ]
    exact Nat.pow_le_pow_right (by decide) dimle
  have dim2 : Module.finrank (ZMod 2) Q = 2 := by
    have hlt : Module.finrank (ZMod 2) Q < 2 → Fintype.card Q ≤ 2 := by
      intro hh
      rw [cardQ]
      exact Nat.pow_le_pow_right (by decide) (show Module.finrank (ZMod 2) Q ≤ 1 by omega)
    omega
  have exact3 : Fintype.card Qnz = 3 := by omega
  let c := Fintype.equivFinOfCardEq exact3
  let color (r : R) := c ⟨label r, nonzero r⟩
  refine ⟨color, by omega, ?_⟩
  intro l i
  have surj : Function.Surjective (colors l) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨colors_inj l, by rw [Fintype.card_coe, exact3, Ncard]⟩).2
  obtain ⟨r, hr⟩ := surj (c.symm i)
  refine ⟨r, ⟨(mem_filter.mp r.property).2, ?_⟩, ?_⟩
  · change c (colors l r) = i
    rw [hr, Equiv.apply_symm_apply]
  · intro s hs
    have hcolor : colors l (⟨s, mem_filter.mpr ⟨mem_univ _, hs.1⟩⟩ : N l) = colors l r := by
      apply c.injective
      have hcolor_r : c (colors l r) = i := by rw [hr, Equiv.apply_symm_apply]
      exact hs.2.trans hcolor_r.symm
    exact congrArg Subtype.val (colors_inj l hcolor)

end Erdos64RainbowAlgebra
