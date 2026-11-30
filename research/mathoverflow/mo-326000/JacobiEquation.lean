import OMAStatements.S_mo_326000

namespace JacobiLower

open OMA.S_mo_326000 Polynomial

noncomputable def frequency (σ : ℝ) (k : ℕ) : ℝ :=
  4 * (k : ℝ) * ((k : ℝ) + σ + 1 / 2)

private lemma denominator_pos (j : ℕ) : 0 < (ascPochhammer ℝ j).eval (1 / 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma amplitude_zero_of_lt (σ : ℝ) {j k : ℕ} (h : k < j) :
    amplitude σ k j = 0 := by
  simp [amplitude, Nat.choose_eq_zero_of_lt h]

private lemma amplitude_recurrence (σ : ℝ) (k j : ℕ) :
    (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) * amplitude σ k (j + 1) +
      4 * ((k : ℝ) - j) * ((k : ℝ) + σ + 1 / 2 + j) * amplitude σ k j = 0 := by
  by_cases hj : j ≤ k
  · have hchoose : (k.choose (j + 1) : ℝ) * (j + 1) =
        (k.choose j : ℝ) * ((k : ℝ) - j) := by
      exact_mod_cast Nat.choose_succ_right_eq k j
    have hp := (denominator_pos j).ne'
    have hq : (1 / 2 : ℝ) + j ≠ 0 := by positivity
    unfold amplitude
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    calc
      _ = 4 * (-1 : ℝ)^j * ((ascPochhammer ℝ j).eval ((k : ℝ) + σ + 1 / 2) /
            (ascPochhammer ℝ j).eval (1 / 2)) * ((k : ℝ) + σ + 1 / 2 + j) *
            ((k.choose j : ℝ) * ((k : ℝ) - j) - (k.choose (j + 1) : ℝ) * (j + 1)) := by
        field_simp
        ring
      _ = 0 := by rw [hchoose, sub_self, mul_zero]
  · rw [amplitude_zero_of_lt σ (by omega : k < j + 1), amplitude_zero_of_lt σ (by omega : k < j)]
    ring

private lemma phi_coeff_even (σ : ℝ) (k j : ℕ) :
    (phi σ k).coeff (2 * j) = amplitude σ k j := by
  unfold phi
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    simp [coeff_monomial, show 2 * i ≠ 2 * j by omega]
  · intro h
    exact (by simpa using (amplitude_zero_of_lt σ (k := k) (j := j)
      (by simpa using h)))

private lemma phi_coeff_odd (σ : ℝ) (k j : ℕ) :
    (phi σ k).coeff (2 * j + 1) = 0 := by
  unfold phi
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  simp [coeff_monomial, show 2 * i ≠ 2 * j + 1 by omega]

private lemma coeff_X_derivative (P : ℝ[X]) (m : ℕ) :
    (X * P.derivative).coeff m = (P.coeff m) * (m : ℝ) := by
  cases m with
  | zero => simp
  | succ m => simp [coeff_X_mul, coeff_derivative]

private lemma coeff_X_sq_second (P : ℝ[X]) (m : ℕ) :
    (X ^ 2 * P.derivative.derivative).coeff m = P.coeff m * (m : ℝ) * ((m : ℝ) - 1) := by
  rcases m with _ | _ | m
  · simp
  · simp [coeff_X_pow_mul']
  · change (X ^ 2 * P.derivative.derivative).coeff (m + 2) =
      P.coeff (m + 2) * (↑(m + 2) : ℝ) * ((↑(m + 2) : ℝ) - 1)
    rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative]
    push_cast
    ring

private lemma coeff_second (P : ℝ[X]) (m : ℕ) :
    P.derivative.derivative.coeff m = P.coeff (m + 2) * ((m : ℝ) + 2) * ((m : ℝ) + 1) := by
  rw [coeff_derivative, coeff_derivative]
  push_cast
  ring

private theorem polynomial_equation (σ : ℝ) (k : ℕ) :
    (1 - X ^ 2) * (phi σ k).derivative.derivative -
      C (2 * σ + 2) * (X * (phi σ k).derivative) + C (frequency σ k) * phi σ k = 0 := by
  ext m
  rw [sub_mul, one_mul, coeff_add, coeff_sub, coeff_sub, coeff_X_sq_second,
    coeff_C_mul, coeff_C_mul, coeff_X_derivative, coeff_second, coeff_zero]
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨j, hj⟩ := hm
    have hm₂ : m + 2 = 2 * (j + 1) := by omega
    rw [hm₂, show m = 2 * j by omega, phi_coeff_even, phi_coeff_even, frequency]
    push_cast
    linear_combination amplitude_recurrence σ k j
  · obtain ⟨j, hj⟩ := hm
    have hm₂ : m + 2 = 2 * (j + 1) + 1 := by omega
    rw [hm₂, show m = 2 * j + 1 by omega, phi_coeff_odd, phi_coeff_odd]
    ring

theorem phi_equation (σ : ℝ) (k : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (phi σ k).derivative.derivative.eval x -
      (2 * σ + 2) * x * (phi σ k).derivative.eval x +
      frequency σ k * (phi σ k).eval x = 0 := by
  have h := congrArg (Polynomial.eval x) (polynomial_equation σ k)
  simpa [mul_assoc] using h

theorem phi_initial (σ : ℝ) (k : ℕ) :
    (phi σ k).eval 0 = 1 ∧ (phi σ k).derivative.eval 0 = 0 := by
  constructor
  · rw [← coeff_zero_eq_eval_zero, show (0 : ℕ) = 2 * 0 by rfl, phi_coeff_even]
    simp [amplitude]
  · rw [← coeff_zero_eq_eval_zero, coeff_derivative, show (0 : ℕ) + 1 = 2 * 0 + 1 by rfl, phi_coeff_odd]
    simp

end JacobiLower
