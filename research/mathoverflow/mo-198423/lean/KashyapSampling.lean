import Mathlib

/-! Exact generating functions for the local sampling recurrence in Kashyap's
balanced-margin inequality. Binomial counts are encoded as coefficients,
so taking a fixed-size sample is a coefficient extraction. -/

namespace Kashyap.Sampling
open Finset Polynomial

/-- Count assignments of b binary slots, weighting those with x ones by f(x). -/
noncomputable def W (b : ℕ) (f : ℕ → ℚ) : ℚ[X] :=
  ∑ x ∈ range (b+1), monomial x ((b.choose x:ℚ)*f x)

@[simp] theorem coeff_W (b : ℕ) (f : ℕ → ℚ) (x : ℕ) :
    (W b f).coeff x = (b.choose x:ℚ)*f x := by
  classical
  rw [W,finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases h : x ≤ b
  · simp [show x < b+1 by omega]
  · simp [Nat.choose_eq_zero_of_lt (show b < x by omega),show ¬x < b+1 by omega]

theorem W_sub (b : ℕ) (f g : ℕ → ℚ) :
    W b (fun x => f x - g x) = W b f - W b g := by
  ext x
  simp [mul_sub]

theorem W_succ (b : ℕ) (f : ℕ → ℚ) :
    W (b+1) f = W b f + X * W b (fun x => f (x+1)) := by
  ext x
  cases x with
  | zero => simp
  | succ x => simp [Nat.choose_succ_succ,add_mul,add_comm]

theorem W_derivative (b : ℕ) (f : ℕ → ℚ) :
    (W (b+1) f).derivative = C ((b:ℚ)+1)*W b (fun x => f (x+1)) := by
  ext x
  simp only [coeff_derivative,coeff_W,coeff_C_mul]
  have h : ((b:ℚ)+1)*(b.choose x:ℚ) = ((b+1).choose (x+1):ℚ)*((x:ℚ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq b x
  nlinarith only [congrArg (fun y : ℚ => y*f (x+1)) h]

/-- The operator induced by removing one marked slot from an exterior block. -/
theorem exterior_difference (b : ℕ) (f : ℕ → ℚ) :
    C ((b:ℚ)+1)*W (b+1) f - (1+X)*(W (b+1) f).derivative =
      -C ((b:ℚ)+1)*W b (fun x => f (x+1)-f x) := by
  rw [W_derivative,W_succ,W_sub]
  ring

private theorem coeff_euler (U : ℚ[X]) (x : ℕ) : (X*U.derivative).coeff x = x*U.coeff x := by
  cases x <;> simp [coeff_derivative,mul_comm]

/-- The polynomial adjoint of the forward difference on a balanced slice. -/
def raise (m a : ℕ) (f : ℕ → ℚ) (x : ℕ) : ℚ :=
  x*((m:ℚ)-a+x)*f (x-1) - ((a:ℚ)-x)*((m:ℚ)-x)*f x

private theorem choose_gap (b x : ℕ) :
    ((b+1).choose x:ℚ)*((b:ℚ)+1-x) = ((b:ℚ)+1)*(b.choose x:ℚ) := by
  by_cases hx : x ≤ b+1
  · have h := Nat.choose_mul_succ_eq b x
    have h' : (b.choose x:ℚ)*((b+1:ℕ):ℚ) = ((b+1).choose x:ℚ)*((b+1-x:ℕ):ℚ) := by exact_mod_cast h
    rw [Nat.cast_sub hx,Nat.cast_add_one] at h'
    linarith only [h']
  · rw [Nat.choose_eq_zero_of_lt (show b+1<x by omega),Nat.choose_eq_zero_of_lt (show b<x by omega)]
    simp

theorem W_raise (m a : ℕ) (f : ℕ → ℚ) :
    W (a+1) (raise m (a+1) f) = C ((a:ℚ)+1)*
      ((C ((m:ℚ)-a)*X - C (m:ℚ))*W a f + (1+X)*(X*(W a f).derivative)) := by
  let U := W a f
  have eq : (C ((m:ℚ)-a)*X-C (m:ℚ))*U + (1+X)*(X*U.derivative) =
      C ((m:ℚ)-a)*(X*U)-C (m:ℚ)*U + (X*U.derivative + X*(X*U.derivative)) := by ring
  change _ = C ((a:ℚ)+1)*((C ((m:ℚ)-a)*X-C (m:ℚ))*U+(1+X)*(X*U.derivative))
  rw [eq]
  ext x
  simp only [coeff_W,coeff_C_mul,coeff_add,coeff_sub,coeff_euler]
  cases x with
  | zero => simp [U,raise]; ring
  | succ x =>
    have h : ((a:ℚ)+1)*(a.choose x:ℚ) = ((a+1).choose (x+1):ℚ)*((x:ℚ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq a x
    have g := choose_gap a (x+1)
    simp only [U,coeff_X_mul,coeff_euler,coeff_W,raise,Nat.add_sub_cancel,Nat.cast_succ] at *
    linear_combination (norm := ring_nf) (-(m:ℚ)+a-x)*f x*h + (-(m:ℚ)+x+1)*f (x+1)*g

/-- Integration by parts on a fixed coefficient of a product. -/
theorem coefficient_transfer (m a : ℕ) (U V : ℚ[X]) :
    (((C ((m:ℚ)+1-a)*X - C ((m:ℚ)+1))*U + (1+X)*(X*U.derivative))*V).coeff (m+1) =
    (U*(C (2*((m:ℚ)+1)-((a:ℚ)+1))*V - (1+X)*V.derivative)).coeff m := by
  have identity : ((C ((m:ℚ)+1-a)*X-C ((m:ℚ)+1))*U+(1+X)*(X*U.derivative))*V =
      C ((m:ℚ)+1-a)*(X*(U*V)) - C ((m:ℚ)+1)*(U*V) +
      (X*(U*V).derivative + X*(X*(U*V).derivative)) - X*(U*((1+X)*V.derivative)) := by
    rw [derivative_mul]; ring
  rw [identity,show U*(C (2*((m:ℚ)+1)-((a:ℚ)+1))*V-(1+X)*V.derivative)=
      C (2*((m:ℚ)+1)-((a:ℚ)+1))*(U*V)-U*((1+X)*V.derivative) by ring]
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_euler,coeff_derivative]
  ring

private theorem exterior_all (b : ℕ) (f : ℕ → ℚ) :
    C (b:ℚ)*W b f - (1+X)*(W b f).derivative = -C (b:ℚ)*W (b-1) (fun x => f (x+1)-f x) := by
  cases b with
  | zero => simp [W]
  | succ b => simpa using exterior_difference b f

/-- Select the block in which the partner of a removed slot lies. -/
theorem exterior_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℕ) (f : ι → ℕ → ℚ) :
    C (∑ i, (b i:ℚ))*(∏ i, W (b i) (f i)) - (1+X)*(∏ i, W (b i) (f i)).derivative =
      ∑ i, -C (b i:ℚ)*W (b i-1) (fun x => f i (x+1)-f i x)*∏ j ∈ univ.erase i, W (b j) (f j) := by
  classical
  rw [map_sum,sum_mul,derivative_prod_finset,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  let T := ∏ j ∈ univ.erase i, W (b j) (f j)
  have fac : (∏ j, W (b j) (f j)) = W (b i) (f i)*T := (mul_prod_erase _ _ (mem_univ i)).symm
  rw [fac,←exterior_all]
  dsimp only [T]
  ring

/-- Mixed-moment recursion for the unnormalized balanced hypergeometric law.
Each summand removes one slot from the distinguished block and its chosen
partner block, and transfers a forward difference to the partner's value. -/
theorem balanced_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m a : ℕ) (b : ι → ℕ) (Q : ℕ → ℚ) (f : ι → ℕ → ℚ)
    (capacity : a+1+∑ i, b i=2*(m+1)) :
    (W (a+1) (raise (m+1) (a+1) Q) * ∏ i, W (b i) (f i)).coeff (m+1) =
      -((a:ℚ)+1)*∑ i, (b i:ℚ)*(W a Q * W (b i-1) (fun x => f i (x+1)-f i x)*
        ∏ j ∈ univ.erase i, W (b j) (f j)).coeff m := by
  have cap : ((a:ℚ)+1)+∑ i, (b i:ℚ) = 2*((m:ℚ)+1) := by exact_mod_cast capacity
  rw [W_raise,mul_assoc,coeff_C_mul,Nat.cast_add_one,coefficient_transfer,
    show 2*((m:ℚ)+1)-((a:ℚ)+1)=∑ i, (b i:ℚ) by linarith only [cap],exterior_product,mul_sum,finsetSum_coeff]
  rw [neg_mul,←mul_neg,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show W a Q * (-C (b i:ℚ)*W (b i-1) (fun x => f i (x+1)-f i x)*
      ∏ j ∈ univ.erase i, W (b j) (f j)) = - (C (b i:ℚ)*(W a Q*W (b i-1) (fun x => f i (x+1)-f i x)*
      ∏ j ∈ univ.erase i, W (b j) (f j))) by ring]
  simp

end Kashyap.Sampling
