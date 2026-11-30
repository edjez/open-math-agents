import OMAStatements.S_mo_429002
import Mathlib

/-! Incidence-graph reduction from CLIQUE. Credit: @edjez. -/

open Finset OMA.S_mo_429002

private theorem strict_gap (k t : ℕ) (hk : 4 ≤ k) (ht : t < k) :
    t.choose 2 + k < k.choose 2 + t := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    by_cases small : k < 4
    · have eqn : k = 3 := by omega
      subst k
      interval_cases t <;> decide
    · have step : (k+1).choose 2 = k + k.choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      rw [step]
      by_cases equal : t = k
      · subst t
        omega
      · have := ih t (by omega) (by omega)
        omega

theorem OMA.solution : type_of% @OMA.S_mo_429002.main := by
  intro n k E pairs hk enough
  constructor
  · constructor
    · rintro ⟨X,size,inside⟩
      refine ⟨X,subset_univ _,E \ X.powersetCard 2,sdiff_subset,?_,?_,?_⟩
      · intro x _ e he hx
        by_cases sub : e ⊆ X
        · exact .inl (sub hx)
        · exact .inr (mem_sdiff.mpr ⟨he,fun h => sub (mem_powersetCard.mp h).1⟩)
      · simp [size]
      · have := card_sdiff_add_card_eq_card inside
        rw [card_powersetCard,size] at this
        omega
    · rintro ⟨X,_,Y,subY,cover,cost,size⟩
      have small : X.card ≤ k := by simpa using cost
      have inside : E \ Y ⊆ X.powersetCard 2 := by
        intro e he
        obtain ⟨inE,outY⟩ := mem_sdiff.mp he
        exact mem_powersetCard.mpr ⟨fun x hx =>
          (cover x (mem_univ _) e inE hx).resolve_right outY, pairs e inE⟩
      have counted := card_le_card inside
      rw [card_powersetCard] at counted
      have partition := card_sdiff_add_card_eq_card subY
      have full : X.card = k := by
        by_contra ne
        have := strict_gap k X.card hk (by omega)
        omega
      refine ⟨X,full,?_⟩
      have eqn : E \ Y = X.powersetCard 2 := by
        apply eq_of_subset_of_card_le inside
        rw [card_powersetCard,full]
        omega
      rw [← eqn]
      exact sdiff_subset
  · calc
      (∑ e ∈ E, e.card) = ∑ _e ∈ E, 2 := sum_congr rfl pairs
      _ = 2 * E.card := by simp [Nat.mul_comm]
