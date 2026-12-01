import Mathlib

/-!
# An L² bound alone does not give the U³ inverse theorem

Source: https://mathoverflow.net/questions/322254
Credit: @edjez

The question specifically proposes bounded mean square when s = 2. On spaces
over the five-element field there are real functions of mean square one and
U³ norm one for which even the largest correlation with a unit-modulus
complex phase tends to zero. For real functions the eight cube factors in
the U³ average have no complex conjugations to track.
-/
namespace OMA.S_mo_322254

abbrev V (m : ℕ) := Fin (2 * m) → ZMod 5

def cube {m : ℕ} (f : V m → ℝ) (x a b c : V m) : ℝ :=
  f x * f (x+a) * f (x+b) * f (x+c) *
    f (x+a+b) * f (x+a+c) * f (x+b+c) * f (x+a+b+c)

theorem main : ∀ m : ℕ, ∃ f : V m → ℝ,
    (∑ x, f x ^ 2) / Fintype.card (V m) = 1 ∧
    (∑ x, ∑ a, ∑ b, ∑ c, cube f x a b c) / (Fintype.card (V m) : ℝ) ^ 4 = 1 ∧
    ∀ φ : V m → ℂ, (∀ x, ‖φ x‖ = 1) →
      ‖(∑ x, (f x : ℂ) * φ x) / (Fintype.card (V m) : ℂ)‖ ≤ (5 : ℝ)⁻¹ ^ m := by
  sorry

end OMA.S_mo_322254
