import Mathlib

namespace JacobiLower

open Polynomial

noncomputable section

/-- The quartic cutoff, with a double zero at each endpoint. -/
def cutoff (a b : ℝ) : Polynomial ℝ := (X - C a)^2 * (C b - X)^2

/-- The coefficient of the mixed term in the cutoff energy identity. -/
def cutoffB (σ a b : ℝ) : Polynomial ℝ :=
  (1 - X^2) * (cutoff a b).derivative + C (2 * σ) * X * cutoff a b

theorem cutoff_integral (σ a b lam : ℝ) (y : Polynomial ℝ) (hlam : 0 < lam)
    (heq : ∀ x : ℝ, (1 - x^2) * y.derivative.derivative.eval x -
      (2 * σ + 2) * x * y.derivative.eval x + lam * y.eval x = 0) :
    (∫ x in a..b, (cutoff a b).eval x *
      ((y.eval x)^2 + (1 - x^2) * (y.derivative.eval x)^2 / lam)) =
      ∫ x in a..b, (2 * (cutoff a b).eval x + (cutoffB σ a b).derivative.eval x / (2 * lam)) *
        (y.eval x)^2 := by
  let W := cutoff a b
  let B := cutoffB σ a b
  let F : Polynomial ℝ :=
    C lam⁻¹ * (W * (1 - X^2) * y * y.derivative - C (1 / 2) * B * y^2)
  let L (x : ℝ) := W.eval x * ((y.eval x)^2 + (1 - x^2) * (y.derivative.eval x)^2 / lam)
  let R (x : ℝ) := (2 * W.eval x + B.derivative.eval x / (2 * lam)) * (y.eval x)^2
  change (∫ x in a..b, L x) = ∫ x in a..b, R x
  have hB (x : ℝ) : B.eval x = (1 - x^2) * W.derivative.eval x + 2 * σ * x * W.eval x := by
    simp [B, W, cutoffB]
  have hF (x : ℝ) : F.derivative.eval x = L x - R x := by
    simp [F, L, R, derivative_mul, derivative_sub, derivative_pow, hB]
    field_simp [ne_of_gt hlam]
    linear_combination 2 * W.eval x * y.eval x * heq x
  have hend (x : ℝ) (hx : x = a ∨ x = b) : F.eval x = 0 := by
    rcases hx with rfl | rfl <;>
      simp [F, W, B, cutoffB, cutoff, derivative_mul, derivative_sub, derivative_pow]
  have hLc : Continuous L := by dsimp [L]; fun_prop
  have hRc : Continuous R := by dsimp [R]; fun_prop
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hF x ▸ F.hasDerivAt x) ((hLc.sub hRc).intervalIntegrable a b)
  change (∫ x in a..b, L x - R x) = F.eval b - F.eval a at hfund
  rw [intervalIntegral.integral_sub (hLc.intervalIntegrable a b) (hRc.intervalIntegrable a b),
    hend a (Or.inl rfl), hend b (Or.inr rfl), sub_zero] at hfund
  exact sub_eq_zero.mp hfund

end

end JacobiLower
