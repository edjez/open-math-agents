import JacobiEnergy
import JacobiCutoff

namespace JacobiLower
open Set Polynomial MeasureTheory

theorem uniform_lower (σ a b : ℝ) (hσ : 0 < σ) (hab : a < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ (y : Polynomial ℝ) (rate : ℝ), 1 ≤ rate → y.eval 0 = 1 →
      (∀ x : ℝ, (1-x^2)*y.derivative.derivative.eval x - (2*σ+2)*x*y.derivative.eval x +
        rate*y.eval x=0) → c ≤ ∫ x in a..b, |y.eval x|^2 := by
  let W := cutoff a b
  let P := (cutoffB σ a b).derivative
  let envelope := fun x : ℝ => 2 * W.eval x + |P.eval x| + 1
  have hcont : Continuous envelope := by dsimp [envelope]; fun_prop
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont.continuousOn
  have hW (x : ℝ) : 0 ≤ W.eval x := by simp [W,cutoff]; positivity
  have hM : 0 < envelope m := by dsimp [envelope]; linarith [hW m, abs_nonneg (P.eval m)]
  have hI : 0 < ∫ x in a..b, W.eval x := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (W.continuous.intervalIntegrable a b) _ hab
    intro x hx
    have h₁ := sub_pos.mpr hx.1
    have h₂ := sub_pos.mpr hx.2
    simp [W, cutoff]
    positivity
  refine ⟨(∫ x in a..b, W.eval x) / envelope m, div_pos hI hM, ?_⟩
  intro y rate hr hy heq
  have hrp : 0 < rate := by linarith
  refine (div_le_iff₀ hM).mpr ?_
  have hL (x : ℝ) : W.eval x ≤ W.eval x * energy rate y x := by
    simpa using mul_le_mul_of_nonneg_left (one_le_energy σ rate y hσ hrp hy heq x) (hW x)
  have hR (x : ℝ) (hx : x ∈ Icc a b) : 2 * W.eval x + P.eval x/(2*rate) ≤ envelope m := by
    have hdiv : P.eval x/(2*rate) ≤ |P.eval x| :=
      (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (div_le_self (abs_nonneg _) (by linarith))
    exact (show 2*W.eval x+P.eval x/(2*rate) ≤ envelope x by dsimp [envelope]; linarith).trans
      (isMaxOn_iff.mp hmax x hx)
  calc
    (∫ x in a..b, W.eval x) ≤ ∫ x in a..b, W.eval x * energy rate y x := by
      apply intervalIntegral.integral_mono_on hab.le (W.continuous.intervalIntegrable a b) _
        (fun x _ => hL x)
      apply Continuous.intervalIntegrable
      dsimp [energy]; fun_prop
    _ = ∫ x in a..b, (2*W.eval x+P.eval x/(2*rate))*(y.eval x)^2 :=
      cutoff_integral σ a b rate y hrp heq
    _ ≤ ∫ x in a..b, (y.eval x)^2 * envelope m := by
      apply intervalIntegral.integral_mono_on hab.le _ _
      · intro x hx
        simpa only [mul_comm (envelope m)] using
          mul_le_mul_of_nonneg_right (hR x hx) (sq_nonneg (y.eval x))
      all_goals apply Continuous.intervalIntegrable; fun_prop
    _ = (∫ x in a..b, |y.eval x|^2) * envelope m := by
      simp only [sq_abs, intervalIntegral.integral_mul_const]

end JacobiLower
