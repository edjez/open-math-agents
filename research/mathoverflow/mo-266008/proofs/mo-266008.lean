import OMAStatements.S_mo_266008
import Mathlib

-- Credit: @edjez
-- Dividing a nonnegative coefficient by a prime increases its complementary
-- denominator. Compare the positive reciprocal factors before multiplying.
theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y h hY
  refine le_trans (Finset.prod_le_prod ?_ ?_) hY
  · intro p hp
    obtain ⟨hprime, hf, hlt⟩ := h p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
    have hdiv := div_le_self hf hp1
    exact inv_nonneg.mpr (by linarith)
  · intro p hp
    obtain ⟨hprime, hf, hlt⟩ := h p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
    exact inv_anti₀ (sub_pos.mpr hlt) (sub_le_sub_left (div_le_self hf hp1) 1)
