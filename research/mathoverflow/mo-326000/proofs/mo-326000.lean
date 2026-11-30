import OMAStatements.S_mo_326000

/-!
# Uniform lower bounds for the polynomial family in MO-326000

A coefficient recurrence gives the differential equation. The energy is bounded below
by its value at zero, and a quartic cutoff transfers that lower bound to the integral
of the square. The argument gives the bound for every degree and every interval
with distinct endpoints.
-/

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

open OMA.S_mo_326000 JacobiLower Polynomial MeasureTheory

private theorem lower_bound_all_degrees (σ a b : ℝ)
    (hσ : 0 < σ) (hab : a < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ ∫ x in a..b, |(phi σ k).eval x| ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := uniform_lower σ a b hσ hab
  refine ⟨min C (b - a), lt_min hC (sub_pos.mpr hab), fun k => ?_⟩
  rcases k with _ | k
  · have hp : phi σ 0 = 1 := by simp [phi, amplitude]
    simp [hp]
  · have hk : 1 ≤ (k.succ : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hs : 1 ≤ (k.succ : ℝ) + σ + 1 / 2 := by linarith
    have hl : 1 ≤ frequency σ k.succ := by
      unfold frequency
      nlinarith [mul_le_mul hk hs zero_le_one (zero_le_one.trans hk)]
    have h := hbound (phi σ k.succ) (frequency σ k.succ) hl
      (phi_initial σ k.succ).1 (phi_equation σ k.succ)
    exact (min_le_left C (b - a)).trans h

theorem OMA.solution : type_of% @OMA.S_mo_326000.main := by
  intro σ hσ a b _ hab _
  obtain ⟨c, hc, h⟩ := lower_bound_all_degrees σ a b hσ hab
  exact ⟨c, hc, fun k _ => h k⟩
