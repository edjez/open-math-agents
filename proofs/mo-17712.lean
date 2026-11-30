import OMAStatements.S_mo_17712
import Mathlib

/-! A bounded homogeneous quartic is nonnegative by scaling. In the other
direction, minimize it on the Euclidean unit sphere. The derivative in each
coordinate of the homogeneous deficit gives the real unit eigenvalue equations. -/

open OMA.S_mo_17712
open scoped BigOperators

namespace QuarticCriterion

variable {N : ℕ}
private abbrev Vec (N : ℕ) := Fin N → ℝ

private noncomputable def form (A : Coeff N) (x y z w : Vec N) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x i * y j * z k * w l

private theorem swap12 (A : Coeff N) (h : TotallySymmetric A) (x y z w : Vec N) :
    form A x y z w = form A y x z w := by
  unfold form
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  rw [(h j i k l).1]
  ring

private theorem swap23 (A : Coeff N) (h : TotallySymmetric A) (x y z w : Vec N) :
    form A x y z w = form A x z y w := by
  unfold form
  apply Finset.sum_congr rfl; intro i _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  rw [(h i k j l).2.1]
  ring

private theorem swap34 (A : Coeff N) (h : TotallySymmetric A) (x y z w : Vec N) :
    form A x y z w = form A x y w z := by
  unfold form
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  rw [(h i j l k).2.2]
  ring

private noncomputable def lengthSq (x : Vec N) : ℝ := ∑ i, x i ^ 2

private theorem quartic_scale (A : Coeff N) (x : Vec N) (t : ℝ) :
    quartic A (fun i => t * x i) = t ^ 4 * quartic A x := by
  simp only [quartic, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

private theorem lengthSq_scale (x : Vec N) (t : ℝ) :
    lengthSq (fun i => t * x i) = t ^ 2 * lengthSq x := by
  simp [lengthSq, mul_pow, Finset.mul_sum]

private theorem lineDeriv (A : Coeff N) (hA : TotallySymmetric A) (x y : Vec N) :
    HasDerivAt (fun t : ℝ => quartic A (fun i => x i + t * y i)) (4 * form A y x x x) 0 := by
  have h (i : Fin N) : HasDerivAt (fun t : ℝ => x i + t * y i) (y i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y i)).const_add (x i)
  have hsum : HasDerivAt (fun t : ℝ => quartic A (fun i => x i + t * y i))
      (form A y x x x + form A x y x x + form A x x y x + form A x x x y) 0 := by
    unfold quartic form
    simp only [← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum; intro i _
    apply HasDerivAt.fun_sum; intro j _
    apply HasDerivAt.fun_sum; intro k _
    apply HasDerivAt.fun_sum; intro l _
    convert (((((h i).const_mul (A i j k l)).mul (h j)).mul (h k)).mul (h l)) using 1 <;>
      first | rfl | (simp [Pi.mul_apply]; ring)
  rw [swap34 A hA x x x y, swap23 A hA x x y x, swap12 A hA x y x x] at hsum
  convert hsum using 1
  ring

private theorem contract (A : Coeff N) (x : Vec N) (i : Fin N) :
    form A (Pi.single i 1) x x x = ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l := by
  classical
  unfold form
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    simp [Pi.single_eq_of_ne hbi]
  · simp

private theorem eigenvalue_value (A : Coeff N) (r : ℝ) (x : Vec N)
    (hx : lengthSq x = 1)
    (he : ∀ i, (∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) = r * x i) :
    quartic A x = r := by
  calc
    quartic A x = ∑ i, x i * (∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) := by
      unfold quartic
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro l _
      ring
    _ = r * lengthSq x := by
      simp only [he, lengthSq, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      ring
    _ = r := by rw [hx, mul_one]

private theorem coordinate_le_lengthSq (x : Vec N) (i : Fin N) : x i ^ 2 ≤ lengthSq x :=
  Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

private theorem lengthSq_nonneg (x : Vec N) : 0 ≤ lengthSq x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

private theorem zero_of_lengthSq_zero {x : Vec N} (hx : lengthSq x = 0) : x = 0 := by
  funext i
  have h := coordinate_le_lengthSq x i
  rw [hx] at h
  change x i = 0
  nlinarith [sq_nonneg (x i)]

private theorem normalized_unit (x : Vec N) (hx : 0 < lengthSq x) :
    lengthSq (fun i => (Real.sqrt (lengthSq x))⁻¹ * x i) = 1 := by
  rw [lengthSq_scale, inv_pow, Real.sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']

private theorem unit_compact (N : ℕ) : IsCompact {x : Vec N | lengthSq x = 1} := by
  have hc : Continuous (lengthSq (N := N)) := by unfold lengthSq; fun_prop
  apply (isCompact_Icc (α := Vec N) (a := fun _ => -1) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_eq hc continuous_const)
  intro x hx
  change lengthSq x = 1 at hx
  constructor <;> intro i <;> have h := coordinate_le_lengthSq x i <;>
    rw [hx] at h <;> dsimp <;> nlinarith

private theorem homogeneous_min (A : Coeff N) (v : Vec N)
    (hm : IsMinOn (quartic A) {x | lengthSq x = 1} v) (y : Vec N) :
    quartic A v * (lengthSq y) ^ 2 ≤ quartic A y := by
  by_cases hy : lengthSq y = 0
  · rw [hy, zero_of_lengthSq_zero hy]
    simp [quartic]
  have hp : 0 < lengthSq y := lt_of_le_of_ne (lengthSq_nonneg y) (Ne.symm hy)
  have h := isMinOn_iff.mp hm _ (normalized_unit y hp)
  rw [quartic_scale, inv_pow, ← div_eq_inv_mul] at h
  have h' := (le_div_iff₀ (pow_pos (Real.sqrt_pos.2 hp) 4)).mp h
  have hs : (Real.sqrt (lengthSq y)) ^ 4 = (lengthSq y)^2 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt hp.le]
  rwa [hs] at h'

private theorem lengthSq_coordinate_deriv (x : Vec N) (i : Fin N) :
    HasDerivAt (fun t : ℝ => lengthSq (fun j => x j + t * (Pi.single i 1 : Vec N) j))
      (2 * x i) 0 := by
  classical
  have hsum : HasDerivAt (fun t : ℝ => lengthSq (fun j => x j + t * (Pi.single i 1 : Vec N) j))
      (∑ j, 2 * x j * (Pi.single i 1 : Vec N) j) 0 := by
    unfold lengthSq
    apply HasDerivAt.fun_sum; intro j _
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single i 1 : Vec N) j)).const_add (x j)).fun_pow 2
    simpa using! h
  simpa [Pi.single_apply, mul_ite] using hsum

private theorem minimizing_eigenpair (A : Coeff N) (hA : TotallySymmetric A)
    (v : Vec N) (hv : lengthSq v = 1) (hm : IsMinOn (quartic A) {x | lengthSq x = 1} v) :
    IsRealUnitEigenvalue A (quartic A v) := by
  refine ⟨v, hv, fun i => ?_⟩
  let line (t : ℝ) : Vec N := fun j => v j + t * (Pi.single i 1 : Vec N) j
  have atZero : line 0 = v := by ext j; simp [line]
  have hextr : IsLocalMin (fun t => quartic A (line t) - quartic A v * lengthSq (line t)^2) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa [atZero, hv] using sub_nonneg.mpr (homogeneous_min A v hm (line t))
  have hq := lineDeriv A hA v (Pi.single i 1)
  have hl := lengthSq_coordinate_deriv v i
  have hd := (hq.sub ((hl.pow 2).const_mul (quartic A v))).deriv
  change deriv (fun t => quartic A (line t) - quartic A v * lengthSq (line t)^2) 0 = _ at hd
  rw [hextr.deriv_eq_zero, contract] at hd
  simp [hv] at hd
  linarith

private theorem nonneg_of_bounded (A : Coeff N) {b : ℝ} (hb : ∀ x, b ≤ quartic A x) (x : Vec N) :
    0 ≤ quartic A x := by
  by_contra! hq
  let t := |b / quartic A x| + 2
  have ht : 1 ≤ t := by dsimp [t]; linarith [abs_nonneg (b / quartic A x)]
  have hg : b / quartic A x < t := by dsimp [t]; linarith [le_abs_self (b / quartic A x)]
  have hg' : b / quartic A x < t^4 := hg.trans_le (by simpa using pow_le_pow_right₀ ht (show 1 ≤ 4 by decide))
  have hbad := (div_lt_iff_of_neg hq).mp hg'
  have hlow := hb (fun i => t * x i)
  rw [quartic_scale] at hlow
  linarith

end QuarticCriterion

open QuarticCriterion in
theorem OMA.solution : type_of% @OMA.S_mo_17712.main := by
  intro N A hA
  constructor
  · rintro ⟨b, hb⟩ r ⟨x, hx, he⟩
    rw [← eigenvalue_value A r x hx he]
    exact nonneg_of_bounded A hb x
  · intro hen
    refine ⟨0, fun x => ?_⟩
    by_contra! hneg
    have hp : 0 < lengthSq x := by
      by_contra! h
      have hz := zero_of_lengthSq_zero (le_antisymm h (lengthSq_nonneg x))
      simp [hz, quartic] at hneg
    have hn : Set.Nonempty {y : Fin N → ℝ | lengthSq y = 1} := ⟨_, normalized_unit x hp⟩
    have hc : Continuous (quartic A) := by unfold quartic; fun_prop
    obtain ⟨v, hv, hm⟩ := (unit_compact N).exists_isMinOn hn hc.continuousOn
    have hq := hen _ (minimizing_eigenpair A hA v hv hm)
    exact (not_lt_of_ge ((mul_nonneg hq (sq_nonneg _)).trans (homogeneous_min A v hm x))) hneg
