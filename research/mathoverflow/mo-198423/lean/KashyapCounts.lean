import KashyapSampling

/-! Fixed-size sampling as a sum over the possible block counts. -/

namespace Kashyap.Counts

open Finset Polynomial Sampling

/-- Positions in the support of the count in a block of size `b`. -/
abbrev Index (m b : ℕ) := Fin (min b (2*m-b)+1)

/-- Number of selected slots represented by a support position. -/
def count (m b : ℕ) (x : Index m b) : ℕ := b-m+x.val

private theorem coeff_prod_W_fin {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (b : V → ℕ) (f : V → ℕ → ℚ) :
    (∏ i, W (b i) (f i)).coeff m =
      ∑ x : ∀ i, Fin (b i+1), if (∑ i, (x i).val) = m then
        ∏ i, (((b i).choose (x i).val : ℚ) * f i (x i).val) else 0 := by
  have single (i : V) : W (b i) (f i) =
      ∑ x : Fin (b i+1), monomial x.val (((b i).choose x.val : ℚ) * f i x.val) := by
    rw [W]
    exact (Fin.sum_univ_eq_sum_range
      (fun x => monomial x (((b i).choose x : ℚ) * f i x)) (b i+1)).symm
  simp_rw [single, Fintype.prod_sum, finsetSum_coeff]
  apply sum_congr rfl
  intro x _
  simp_rw [← C_mul_X_pow_eq_monomial]
  rw [prod_mul_distrib, ← map_prod C, prod_pow_eq_pow_sum,
    C_mul_X_pow_eq_monomial, coeff_monomial]

/-- The coefficient of the product counts exactly those block allocations with total `m`. -/
theorem coeff_prod_W {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (b : V → ℕ) (f : V → ℕ → ℚ) (cap : ∑ i, b i = 2*m) :
    (∏ i, W (b i) (f i)).coeff m =
      ∑ x : ∀ i, Index m (b i), if (∑ i, count m (b i) (x i)) = m then
        ∏ i, (((b i).choose (count m (b i) (x i)) : ℚ) * f i (count m (b i) (x i)))
      else 0 := by
  rw [coeff_prod_W_fin, ← sum_filter, ← sum_filter]
  have cap_le (i : V) : b i ≤ 2*m := by
    rw [← cap]
    exact single_le_sum (fun j _ => Nat.zero_le (b j)) (mem_univ i)
  have support (x : ∀ i, Fin (b i+1)) (hx : (∑ i, (x i).val) = m) (i : V) :
      b i-m ≤ (x i).val ∧ (x i).val ≤ m := by
    have hb := sum_erase_add univ b (mem_univ i)
    have hx' := sum_erase_add univ (fun j => (x j).val) (mem_univ i)
    have le : (∑ j ∈ univ.erase i, (x j).val) ≤ ∑ j ∈ univ.erase i, b j :=
      sum_le_sum (fun j _ => Nat.le_of_lt_succ (x j).isLt)
    omega
  have emb (x : ∀ i, Index m (b i)) (i : V) : count m (b i) (x i) < b i+1 := by
    have h := (x i).isLt
    have hb := cap_le i
    unfold count
    omega
  have inv (x : ∀ i, Fin (b i+1)) (hx : (∑ i, (x i).val) = m) (i : V) :
      (x i).val - (b i-m) < min (b i) (2*m-b i)+1 := by
    have h := (x i).isLt
    have hb := cap_le i
    have hs := support x hx i
    omega
  symm
  refine sum_bij' (fun x _ i => ⟨count m (b i) (x i), emb x i⟩)
    (fun x hx i => ⟨(x i).val - (b i-m), inv x (mem_filter.mp hx).2 i⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simpa only [mem_filter, mem_univ, true_and] using hx
  · intro x hx
    simp only [mem_filter, mem_univ, true_and]
    convert (mem_filter.mp hx).2 using 2 with i
    have h := (support x (mem_filter.mp hx).2 i).1
    exact Nat.add_sub_of_le h
  · intro x hx
    funext i
    apply Fin.ext
    simp [count]
  · intro x hx
    funext i
    apply Fin.ext
    have h := (support x (mem_filter.mp hx).2 i).1
    unfold count
    simp only
    omega
  · intro x hx
    rfl

theorem W_one (b : ℕ) : W b (fun _ => 1) = (1 + X)^b := by
  ext x
  simp [coeff_one_add_X_pow]

/-- The total number of size-`m` samples is the central binomial coefficient. -/
theorem coeff_prod_W_one {V : Type*} [Fintype V] (m : ℕ) (b : V → ℕ)
    (cap : ∑ i, b i = 2*m) :
    (∏ i, W (b i) (fun _ => 1)).coeff m = ((2*m).choose m : ℚ) := by
  simp_rw [W_one, prod_pow_eq_pow_sum, cap, coeff_one_add_X_pow]

end Kashyap.Counts
