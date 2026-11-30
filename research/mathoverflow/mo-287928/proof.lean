import OMAStatements.S_mo_287928

-- Credit: @edjez
open OMA.S_mo_287928

/-- Frobenius error is a convex combination of the three errors obtained
by placing the simple eigenvalue on a coordinate axis. -/
private lemma split_error (a b c μ ν : ℝ) (w : Fin 3 → ℝ) (hw : (∑ i, w i ^ 2) = 1) :
    errorSq ![a,b,c] μ ν w =
      w 0 ^ 2 * ((a-ν)^2 + (b-μ)^2 + (c-μ)^2) +
      w 1 ^ 2 * ((a-μ)^2 + (b-ν)^2 + (c-μ)^2) +
      w 2 ^ 2 * ((a-μ)^2 + (b-μ)^2 + (c-ν)^2) := by
  simp [errorSq, Fin.sum_univ_succ, Matrix.diagonal, Matrix.vecMulVec] at hw ⊢
  linear_combination
    ((ν-μ)^2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) -
      ((a-μ)^2 + (b-μ)^2 + (c-μ)^2)) * hw

theorem OMA.solution : type_of% @OMA.S_mo_287928.main := by
  intro A hA σ a b c hac hbc
  constructor
  · simp [errorSq, Fin.sum_univ_succ, Matrix.diagonal, Matrix.vecMulVec]
    ring
  · intro μ ν w hw
    rw [split_error a b c μ ν w hw]
    have h0 : (a-b)^2/2 ≤ (a-ν)^2 + (b-μ)^2 + (c-μ)^2 := by
      nlinarith only [hbc, sq_nonneg (b+c-2*μ), sq_nonneg (a-ν)]
    have h1 : (a-b)^2/2 ≤ (a-μ)^2 + (b-ν)^2 + (c-μ)^2 := by
      nlinarith only [hac, sq_nonneg (a+c-2*μ), sq_nonneg (b-ν)]
    have h2 : (a-b)^2/2 ≤ (a-μ)^2 + (b-μ)^2 + (c-ν)^2 := by
      nlinarith only [sq_nonneg (a+b-2*μ), sq_nonneg (c-ν)]
    have weighted := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left h0 (sq_nonneg (w 0)))
      (mul_le_mul_of_nonneg_left h1 (sq_nonneg (w 1))))
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg (w 2)))
    simp [Fin.sum_univ_succ] at hw
    calc
      _ = (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * ((a-b)^2/2) := by
        rw [show w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 by linarith]
        simp
      _ ≤ _ := by simpa only [add_mul] using weighted
