import Mathlib

/-!
# Selecting pairs by polynomial parity

Each right vertex carrying a triple has two binary variables. The three
incidences use the values x, y, and x + y. A quadratic polynomial at a left
vertex rules out selected degree one or two. Chevalley–Warning gives a
nonzero assignment when the number of constrained left vertices is
less than the number of right triples.
-/

namespace Erdos64Polynomial

open Finset MvPolynomial
open scoped Classical

private def forms (x y : ZMod 2) (i : Fin 3) : ZMod 2 :=
  if i = 0 then x else if i = 1 then y else x + y

private def edgeValue {R : Type*} (w : R × Fin 2 → ZMod 2) (e : R × Fin 3) : ZMod 2 :=
  forms (w (e.1, 0)) (w (e.1, 1)) e.2

private noncomputable def edgePoly {R : Type*} (e : R × Fin 3) : MvPolynomial (R × Fin 2) (ZMod 2) :=
  if e.2 = 0 then X (e.1, 0) else if e.2 = 1 then X (e.1, 1) else X (e.1, 0) + X (e.1, 1)

private theorem edge_degree {R : Type*} (e : R × Fin 3) : (edgePoly e).totalDegree ≤ 1 := by
  unfold edgePoly
  split_ifs
  · simp
  · simp
  · exact (totalDegree_add _ _).trans (by simp)

private theorem eval_edge {R : Type*} (w : R × Fin 2 → ZMod 2) (e : R × Fin 3) :
    eval w (edgePoly e) = edgeValue w e := by
  unfold edgePoly edgeValue forms
  split_ifs <;> simp

private noncomputable def badTest {R : Type*} (U : Finset (R × Fin 3)) :
    MvPolynomial (R × Fin 2) (ZMod 2) :=
  (∑ e ∈ U, edgePoly e) + ∑ T ∈ U.powersetCard 2, ∏ e ∈ T, edgePoly e

private theorem test_degree {R : Type*} (U : Finset (R × Fin 3)) : (badTest U).totalDegree ≤ 2 := by
  classical
  have hLinear : (∑ e ∈ U, edgePoly e).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le (fun e _ => edge_degree e)
  have hQuadratic : (∑ T ∈ U.powersetCard 2, ∏ e ∈ T, edgePoly e).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro T hT
    calc
      _ ≤ ∑ e ∈ T, (edgePoly e).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _e ∈ T, (1 : ℕ) := sum_le_sum (fun e _ => edge_degree e)
      _ = 2 := by simp [(mem_powersetCard.mp hT).2]
  exact (totalDegree_add _ _).trans (max_le (hLinear.trans (by decide)) hQuadratic)

private theorem eq_one_of_ne_zero (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | contradiction | rfl

private theorem eval_test {R : Type*} (U : Finset (R × Fin 3)) (w : R × Fin 2 → ZMod 2) :
    let S := U.filter (fun e => edgeValue w e ≠ 0)
    eval w (badTest U) = (S.card : ZMod 2) + ((S.card.choose 2 : ℕ) : ZMod 2) := by
  classical
  intro S
  simp only [badTest, map_add, map_sum, map_prod, eval_edge]
  congr 1
  · calc
      _ = ∑ e ∈ U, if edgeValue w e ≠ 0 then (1 : ZMod 2) else 0 := by
        apply sum_congr rfl
        intro e _
        by_cases h : edgeValue w e = 0
        · simp [h]
        · simp [eq_one_of_ne_zero _ h]
      _ = _ := sum_boole _ _
  · have prod_indicator (T : Finset (R × Fin 3)) (hT : T ⊆ U) :
        (∏ e ∈ T, edgeValue w e) = if T ⊆ S then 1 else 0 := by
      by_cases h : T ⊆ S
      · rw [if_pos h]
        exact prod_eq_one (fun e he => eq_one_of_ne_zero _ (mem_filter.mp (h he)).2)
      · rw [if_neg h]
        obtain ⟨e, he, notS⟩ := Finset.not_subset.mp h
        have hz : edgeValue w e = 0 := by
          by_contra! hn
          exact notS (mem_filter.mpr ⟨hT he, hn⟩)
        exact prod_eq_zero he hz
    calc
      _ = ∑ T ∈ U.powersetCard 2, if T ⊆ S then (1 : ZMod 2) else 0 := by
        apply sum_congr rfl
        intro T hT
        exact prod_indicator T (mem_powersetCard.mp hT).1
      _ = (((U.powersetCard 2).filter (fun T => T ⊆ S)).card : ZMod 2) := sum_boole _ _
      _ = _ := by
        have hSet : (U.powersetCard 2).filter (fun T => T ⊆ S) = S.powersetCard 2 := by
          ext T
          simp only [mem_filter, mem_powersetCard]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, h.1⟩⟩
        rw [hSet, card_powersetCard]

private theorem right_support (x y : ZMod 2) :
    ((univ : Finset (Fin 3)).filter fun i => forms x y i ≠ 0).card =
      if x = 0 ∧ y = 0 then 0 else 2 := by
  decide +revert

private theorem exists_assignment {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (T : Finset L) (strict : T.card < Fintype.card R) :
    ∃ w : R × Fin 2 → ZMod 2, w ≠ 0 ∧ ∀ l ∈ T,
      eval w (badTest (univ.filter (fun e : R × Fin 3 => triples e.1 e.2 = l))) = 0 := by
  classical
  let U (l : L) : Finset (R × Fin 3) := univ.filter (fun e => triples e.1 e.2 = l)
  let test (l : L) := badTest (U l)
  have smaller : (∑ l ∈ T, (test l).totalDegree) < Fintype.card (R × Fin 2) := by
    calc
      _ ≤ ∑ _l ∈ T, (2 : ℕ) := sum_le_sum (fun l _ => test_degree (U l))
      _ < _ := by
        rw [sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
        change T.card * 2 < Fintype.card R * 2
        omega
  have even := char_dvd_card_solutions_of_sum_lt (s := T) (f := test) 2 smaller
  let Sol := {w : R × Fin 2 → ZMod 2 // ∀ l ∈ T, eval w (test l) = 0}
  let zero : Sol := ⟨0, by
    intro l _
    have he (e : R × Fin 3) : edgeValue (0 : R × Fin 2 → ZMod 2) e = 0 := by
      unfold edgeValue forms
      split_ifs <;> simp
    simpa [test, he] using (eval_test (U l) (0 : R × Fin 2 → ZMod 2))⟩
  have many : 1 < Fintype.card Sol := by
    have pos : 0 < Fintype.card Sol := Fintype.card_pos_iff.mpr ⟨zero⟩
    obtain ⟨k, hk⟩ := even
    simp only [← Nat.card_eq_fintype_card] at hk pos ⊢
    change Nat.card Sol = 2 * k at hk
    omega
  let : Nontrivial Sol := Fintype.one_lt_card_iff_nontrivial.mp many
  obtain ⟨s, different⟩ := exists_ne zero
  exact ⟨s.val, fun h => different (Subtype.ext h),
    fun l hl => s.property l hl⟩

private theorem degree_zero_or_at_least_three (d : ℕ)
    (heval : (d : ZMod 2) + ((d.choose 2 : ℕ) : ZMod 2) = 0) : d = 0 ∨ 3 ≤ d := by
  by_contra! bad
  have small : d = 1 ∨ d = 2 := by omega
  rcases small with h | h
  · subst d
    exact (by decide : (↑(1 : ℕ) : ZMod 2) + ↑((1 : ℕ).choose 2) ≠ 0) heval
  · subst d
    exact (by decide : (↑(2 : ℕ) : ZMod 2) + ↑((2 : ℕ).choose 2) ≠ 0) heval

/-- Select pairs from the right triples, requiring selected degree zero or at
least three at each member of a strictly smaller constrained left set. -/
theorem exists_even_pairs_on {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (T : Finset L) (strict : T.card < Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ∈ T, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  let U (l : L) : Finset (R × Fin 3) := univ.filter (fun e => triples e.1 e.2 = l)
  obtain ⟨w, wne, roots⟩ := exists_assignment triples T strict
  let active (r : R) : Finset (Fin 3) := univ.filter (fun i => edgeValue w (r, i) ≠ 0)
  let pairs (r : R) := (active r).image (triples r)
  have size (r : R) : (pairs r).card = if w (r, 0) = 0 ∧ w (r, 1) = 0 then 0 else 2 := by
    rw [show pairs r = (active r).image (triples r) from rfl, card_image_of_injective _ (triples r).injective]
    exact right_support _ _
  have somePair : ∃ r, (pairs r).Nonempty := by
    by_contra! no
    apply wne
    funext x
    obtain ⟨r, i⟩ := x
    have count : (pairs r).card = 0 := card_eq_zero.mpr (no r)
    rw [size] at count
    split_ifs at count with h
    · fin_cases i <;> first | exact h.1 | exact h.2
  refine ⟨pairs, somePair, ?_, ?_, ?_⟩
  · intro r
    exact image_subset_image (subset_univ _)
  · intro r h
    have positive := card_pos.mpr h
    rw [size] at positive ⊢
    split_ifs at positive ⊢ <;> omega
  · intro l hl
    let S := (U l).filter (fun e => edgeValue w e ≠ 0)
    have rel (r : R) : l ∈ pairs r ↔ ∃ i : Fin 3, edgeValue w (r, i) ≠ 0 ∧ triples r i = l := by
      simp [pairs, active]
    have hCard : S.card = (univ.filter (fun r => l ∈ pairs r)).card := by
      refine card_bij (fun e _ => e.1) ?_ ?_ ?_
      · rintro ⟨r, i⟩ h
        have h' := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_univ _, (rel r).mpr ⟨i, h'.2, (mem_filter.mp h'.1).2⟩⟩
      · rintro ⟨r, i⟩ hi ⟨r', j⟩ hj eq
        change r = r' at eq
        subst r'
        congr 1
        apply (triples r).injective
        exact ((mem_filter.mp (mem_filter.mp hi).1).2).trans ((mem_filter.mp (mem_filter.mp hj).1).2).symm
      · intro r hr
        obtain ⟨i, hv, ht⟩ := (rel r).mp (mem_filter.mp hr).2
        exact ⟨(r, i), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ht⟩, hv⟩, rfl⟩
    have root : eval w (badTest (U l)) = 0 := roots l hl
    have hEval := eval_test (U l) w
    change eval w (badTest (U l)) = (S.card : ZMod 2) + ((S.card.choose 2 : ℕ) : ZMod 2) at hEval
    rw [root, hCard] at hEval
    exact degree_zero_or_at_least_three _ hEval.symm

/-- At equal color-class sizes, at most one left vertex needs exemption. -/
theorem exists_even_pairs_away_from {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (a : L) (balance : Fintype.card L ≤ Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  have smaller : ((univ : Finset L).erase a).card < Fintype.card R := by
    rw [card_erase_of_mem (mem_univ a), card_univ]
    have pos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  obtain ⟨pairs, nonempty, subset, size, degree⟩ := exists_even_pairs_on triples _ smaller
  exact ⟨pairs, nonempty, subset, size, fun l h => degree l (mem_erase.mpr ⟨h, mem_univ _⟩)⟩

/-- With strictly more right triples, all used left vertices have degree at
least three. -/
theorem exists_even_pairs {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (strict : Fintype.card L < Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  obtain ⟨pairs, nonempty, subset, size, degree⟩ :=
    exists_even_pairs_on triples univ (card_univ.trans_lt strict)
  exact ⟨pairs, nonempty, subset, size, fun l => degree l (mem_univ _)⟩

end Erdos64Polynomial
