import Mathlib

namespace JacobiLower
open Polynomial Set

noncomputable def energy (rate : ℝ) (y : Polynomial ℝ) (x : ℝ) : ℝ :=
  (y.eval x)^2 + (1-x^2)*(y.derivative.eval x)^2/rate

private theorem energy_derivative (σ rate : ℝ) (y : Polynomial ℝ) (hrate : 0 < rate)
    (heq : ∀ x : ℝ, (1-x^2)*y.derivative.derivative.eval x -
      (2*σ+2)*x*y.derivative.eval x + rate*y.eval x = 0) (x : ℝ) :
    HasDerivAt (energy rate y) ((4*σ+2)*x*(y.derivative.eval x)^2/rate) x := by
  have h₁ := (y.hasDerivAt x).pow 2
  have h₂ := ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).mul
    ((y.derivative.hasDerivAt x).pow 2)
  convert h₁.add (h₂.div_const rate) using 1
  all_goals try rfl
  all_goals simp only [Pi.pow_apply, Pi.sub_apply, id_eq, Nat.cast_ofNat, zero_sub, mul_one]
  all_goals field_simp [ne_of_gt hrate]
  all_goals linear_combination -2*y.derivative.eval x * heq x

theorem one_le_energy (σ rate : ℝ) (y : Polynomial ℝ) (hσ : 0 < σ) (hrate : 0 < rate)
    (hy : y.eval 0 = 1)
    (heq : ∀ x : ℝ, (1-x^2)*y.derivative.derivative.eval x -
      (2*σ+2)*x*y.derivative.eval x + rate*y.eval x = 0) (x : ℝ) : 1 ≤ energy rate y x := by
  have hd := energy_derivative σ rate y hrate heq
  have hc : Continuous (energy rate y) := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have h₀ : 1 ≤ energy rate y 0 := by
    simp only [energy, hy, one_pow, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul]
    linarith [div_nonneg (sq_nonneg (y.derivative.eval 0)) hrate.le]
  apply h₀.trans
  by_cases hx : 0 ≤ x
  · have hm : MonotoneOn (energy rate y) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hc.continuousOn
        (fun t _ => (hd t).hasDerivWithinAt) (by
          intro t ht
          have hpos : 0 ≤ t := interior_subset ht
          positivity)
    exact hm (by simp) hx hx
  · have hle : x ≤ 0 := le_of_not_ge hx
    have hm : AntitoneOn (energy rate y) (Iic 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0) hc.continuousOn
        (fun t _ => (hd t).hasDerivWithinAt) (by
          intro t ht
          have hmem : t ∈ Iic (0:ℝ) := interior_subset ht
          have hneg : t ≤ 0 := hmem
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg)
              (sq_nonneg _)) hrate.le)
    exact hm hle (by simp) hle

end JacobiLower
