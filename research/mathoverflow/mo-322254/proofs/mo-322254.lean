import OMAStatements.S_mo_322254
import Mathlib

-- Credit: @edjez
open OMA.S_mo_322254

theorem OMA.solution : type_of% @OMA.S_mo_322254.main := by
  intro m
  classical
  let A : ℝ := 5 ^ m
  let f : V m → ℝ := fun x => if x = 0 then A else 0
  have hA : 0 < A := by positivity
  have hc : (Fintype.card (V m) : ℝ) = A ^ 2 := by
    simp [V, A, Fintype.card_pi, Nat.mul_comm 2 m, pow_mul]
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [hc]
    simp [f, ite_pow, hA.ne']
  · have hcube (x a b c : V m) : cube f x a b c =
        if x = 0 then (if a = 0 then (if b = 0 then (if c = 0 then A ^ 8 else 0)
          else 0) else 0) else 0 := by
      by_cases hx : x = 0
      · subst x
        by_cases ha : a = 0
        · subst a
          by_cases hb : b = 0
          · subst b
            by_cases hd : c = 0
            · subst c; simp [cube, f]; ring
            · simp [cube, f, hd]
          · simp [cube, f, hb]
        · simp [cube, f, ha]
      · simp [cube, f, hx]
    simp_rw [hcube]
    rw [hc]
    simp [← pow_mul, hA.ne']
  · intro φ hφ
    have hs : (∑ x, (f x : ℂ) * φ x) = (A : ℂ) * φ 0 := by
      rw [Finset.sum_eq_single (0 : V m)]
      · simp [f]
      · intro b _ hb
        simp [f, hb]
      · simp
    rw [hs, norm_div, norm_mul, hφ, mul_one]
    rw [Complex.norm_natCast, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
    change A / A ^ 2 ≤ (5 : ℝ)⁻¹ ^ m
    rw [inv_pow]
    change A / A ^ 2 ≤ A⁻¹
    exact le_of_eq (by field_simp)
