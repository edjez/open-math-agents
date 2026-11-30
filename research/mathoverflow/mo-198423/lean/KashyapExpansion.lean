import Mathlib

/-! The finite orthogonal expansion in the balanced case of Kashyap's
binomial matrix inequality (MathOverflow 198423). -/

namespace Kashyap

open Finset

section Expansion
variable {E : Type*} [Fintype E] [DecidableEq E] {X D : E → Type*}
variable [∀ e, Fintype (X e)] [∀ e, Fintype (D e)]

/-- The coefficient of a product of edge polynomials in a joint law. -/
def moment (law : (∀ e, X e) → ℚ) (p : ∀ e, D e → X e → ℚ) (d : ∀ e, D e) : ℚ :=
  ∑ x, law x * ∏ e, p e (d e) (x e)

private theorem expand_product {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (g : ∀ i, κ i → ℚ) : ∏ i, ∑ j, g i j = ∑ x : ∀ i, κ i, ∏ i, g i (x i) := by
  classical
  simpa using prod_univ_sum (fun i => (univ : Finset (κ i))) g

/-- Expand independent kernels on every edge, then interchange the finite sums. -/
theorem expand_kernels (row col : (∀ e, X e) → ℚ) (p : ∀ e, D e → X e → ℚ)
    (c : ∀ e, D e → ℚ) (K : ∀ e, X e → X e → ℚ)
    (expansion : ∀ e x y, K e x y = ∑ l, c e l * (p e l x * p e l y)) :
    (∑ x, ∑ y, row x * col y * ∏ e, K e (x e) (y e)) =
      ∑ d, (∏ e, c e (d e)) * moment row p d * moment col p d := by
  classical
  simp_rw [expansion,expand_product,prod_mul_distrib,mul_sum]
  conv_lhs => arg 2; intro x; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  unfold moment
  conv_rhs => rw [mul_assoc,Fintype.sum_mul_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

/-- Reproduction of the diagonal from a finite rational orthogonal basis. -/
theorem diagonal_of_basis {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
    (basis : Module.Basis J ℚ (ι → ℚ)) (w : ι → ℚ) (hw : ∀ i, w i ≠ 0)
    (norm : J → ℚ) (hn : ∀ j, norm j ≠ 0)
    (orth : ∀ i j, (∑ x, w x * basis i x * basis j x) = if i=j then norm i else 0)
    (x y : ι) :
    (if x=y then (w x)⁻¹ else 0) = ∑ j, (norm j)⁻¹ * (basis j x * basis j y) := by
  classical
  let f (z : ι) : ℚ := if z=x then (w x)⁻¹ else 0
  let a := basis.repr f
  have repr (z : ι) : ∑ j, a j * basis j z = f z := by
    simpa [a] using congrFun (basis.sum_repr f) z
  have coeff (j : J) : a j * norm j = basis j x := by
    calc
      _ = ∑ i, a i * (if i=j then norm i else 0) := by simp
      _ = ∑ i, ∑ z, a i * (w z*basis i z*basis j z) := by simp_rw [←orth,mul_sum]
      _ = ∑ z, w z * (∑ i, a i*basis i z) * basis j z := by
        rw [sum_comm]
        apply sum_congr rfl
        intro z _
        rw [mul_sum,sum_mul]
        apply sum_congr rfl
        intro i _
        ring
      _ = ∑ z, w z * f z * basis j z := by simp_rw [repr]
      _ = basis j x := by simp [f,mul_ite,ite_mul,hw]
  calc
    _ = f y := by simp [f,eq_comm]
    _ = ∑ j, a j*basis j y := (repr y).symm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [←coeff j]
      field_simp [hn j]

theorem collision_ge_one [∀ e, DecidableEq (X e)]
    (row col : (∀ e, X e) → ℚ) (h : ∀ e, X e → ℚ) (p : ∀ e, D e → X e → ℚ)
    (c : ∀ e, D e → ℚ) (cpos : ∀ e l, 0 ≤ c e l) (d0 : ∀ e, D e)
    (normRow : ∑ x, row x = 1) (normCol : ∑ x, col x = 1)
    (c0 : ∀ e, c e (d0 e) = 1) (p0 : ∀ e x, p e (d0 e) x = 1)
    (diag : ∀ e x y, (if x=y then (h e x)⁻¹ else 0) = ∑ l, c e l*(p e l x*p e l y))
    (sign : ∀ d, 0 ≤ moment row p d * moment col p d) :
    1 ≤ ∑ x, row x * col x * ∏ e, (h e (x e))⁻¹ := by
  classical
  let K := fun (e:E) (x y:X e) => if x=y then (h e x)⁻¹ else (0:ℚ)
  have kprod (x y : ∀ e, X e) : (∏ e, K e (x e) (y e)) =
      if x=y then ∏ e, (h e (x e))⁻¹ else 0 := by
    split_ifs with eq
    · subst y; simp [K]
    · obtain ⟨e,he⟩ : ∃ e, x e ≠ y e := by simpa [funext_iff] using eq
      exact prod_eq_zero (mem_univ e) (by simp [K,he])
  have combined := expand_kernels row col p c K diag
  simp_rw [kprod,mul_ite,mul_zero] at combined
  simp at combined
  simp only [prod_inv_distrib] at *
  rw [combined]
  have term (d : ∀ e, D e) : 0 ≤ (∏ e, c e (d e))*moment row p d*moment col p d := by
    rw [mul_assoc]
    exact mul_nonneg (prod_nonneg fun _ _ => cpos ..) (sign d)
  have lower := single_le_sum (f:=fun d => (∏ e, c e (d e))*moment row p d*moment col p d)
    (fun d _ => term d) (mem_univ d0)
  simpa [moment,c0,p0,normRow,normCol] using lower

end Expansion
end Kashyap
