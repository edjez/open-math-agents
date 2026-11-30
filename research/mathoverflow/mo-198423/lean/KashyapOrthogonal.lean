import KashyapHahn
import KashyapSampling
import KashyapExpansion

/-! Orthogonality and diagonal reproduction for the symmetric Hahn polynomials. -/
namespace Kashyap.Orthogonal

open Polynomial Finset Hahn Sampling

private noncomputable def pair (m b c i j : ℕ) : ℚ :=
  (W b (fun x => H i m b x) * W c (fun x => H j m c x)).coeff m

private theorem W_scale (b : ℕ) (s : ℚ) (f : ℕ → ℚ) :
    W b (fun x => s * f x) = C s * W b f := by
  ext x
  simp [coeff_W]
  ring

private theorem raise_nat (m b i x : ℕ) :
    H (i+1) (m+1:ℕ) (b+1:ℕ) x =
      Sampling.raise (m+1) (b+1) (fun y => H i m b y) x := by
  cases x <;> simp [H,Hahn.raise,Sampling.raise]

private theorem pair_step (m b c i j : ℕ) (cap : b+1+(c+1)=2*(m+1)) :
    pair (m+1) (b+1) (c+1) (i+1) j =
      -((b:ℚ)+1)*((c:ℚ)+1)*rate j ((m:ℚ)+1)*pair m b c i (j-1) := by
  have h := balanced_recurrence (ι:=Unit) m b (fun _ => c+1) (fun x => H i m b x)
    (fun _ x => H j (m+1:ℕ) (c+1:ℕ) x) (by simpa using cap)
  have d (x : ℕ) : H j (m+1:ℕ) (c+1:ℕ) (x+1:ℕ) - H j (m+1:ℕ) (c+1:ℕ) x =
      rate j ((m:ℚ)+1)*H (j-1) m c x := by simpa using difference_all j (m+1:ℕ) (c+1:ℕ) x
  simp only [Finset.univ_unique,Finset.prod_singleton,Finset.sum_singleton,
    Finset.erase_singleton,Finset.prod_empty,mul_one,Nat.add_sub_cancel] at h
  simp_rw [d] at h
  rw [W_scale,show W b (fun x => H i m b x)*(C (rate j ((m:ℚ)+1))*W c (fun x => H (j-1) m c x)) =
      C (rate j ((m:ℚ)+1))*(W b (fun x => H i m b x)*W c (fun x => H (j-1) m c x)) by ring,
    coeff_C_mul] at h
  simp only [pair,raise_nat]
  simp only [Nat.cast_add_one] at h ⊢
  linear_combination h

private theorem pair_lt (m b c i j : ℕ) (cap : b+c=2*m) (hi : i ≤ min b c) (hlt : j < i) :
    pair m b c i j = 0 := by
  induction i generalizing m b c j with
  | zero => omega
  | succ i ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c≠0 by omega)
    rw [pair_step m b c i j cap]
    cases j with
    | zero => simp [rate]
    | succ j => simp [ih m b c j (by omega) (by omega) (by omega)]

private theorem pair_zero_zero (m b c : ℕ) (cap : b+c=2*m) :
    pair m b c 0 0 = ((2*m).choose m : ℚ) := by
  rw [pair,coeff_mul,←cap,Nat.add_choose_eq]
  push_cast
  simp [H]

private theorem pair_sign (m b c i : ℕ) (cap : b+c=2*m) (hi : i ≤ min b c) :
    0 < (-1:ℚ)^i * pair m b c i i := by
  induction i generalizing m b c with
  | zero => simp [pair_zero_zero m b c cap, Nat.choose_pos (show m ≤ 2*m by omega)]
  | succ i ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c≠0 by omega)
    rw [pair_step m b c i (i+1) cap,pow_succ,Nat.add_sub_cancel]
    have pos := ih m b c (by omega) (by omega)
    have im : (i:ℚ) ≤ m := by exact_mod_cast (show i ≤ m by omega)
    have pos' : 0 < rate (i+1:ℕ) ((m:ℚ)+1) := by
      unfold rate
      push_cast
      exact mul_pos (by positivity) (by linarith)
    calc
      0 < (((b:ℚ)+1)*((c:ℚ)+1)*rate (i+1:ℕ) ((m:ℚ)+1))*((-1)^i*pair m b c i i) := by positivity
      _ = _ := by ring

/-- Degree labels and support positions have the same finite cardinality. -/
abbrev Index (m b : ℕ) := Fin (min b (2*m-b)+1)

/-- Number of selected slots represented by a support index. -/
def count (m b : ℕ) (x : Index m b) : ℕ := b-m+x.val

theorem count_bounds (m b : ℕ) (hb : b ≤ 2*m) (x : Index m b) :
    count m b x ≤ b ∧ count m b x ≤ m ∧ m-count m b x ≤ 2*m-b := by
  have := x.isLt
  unfold count
  omega

/-- Hypergeometric probability of a count. -/
def weight (m b : ℕ) (x : Index m b) : ℚ :=
  (b.choose (count m b x):ℚ)*((2*m-b).choose (m-count m b x):ℚ)/((2*m).choose m:ℚ)

def poly (m b : ℕ) (i x : Index m b) : ℚ := H i.val m b (count m b x)

def norm (m b : ℕ) (i : Index m b) : ℚ := ∑ x, weight m b x * poly m b i x * poly m b i x

theorem weight_pos (m b : ℕ) (hb : b ≤ 2*m) (x : Index m b) : 0 < weight m b x := by
  obtain ⟨h₁,_,h₂⟩ := count_bounds m b hb x
  unfold weight
  exact div_pos (mul_pos (by exact_mod_cast Nat.choose_pos h₁) (by exact_mod_cast Nat.choose_pos h₂))
    (by exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega))

/-- Every feasible count occurs at exactly one support position. -/
theorem exists_count (m b z : ℕ) (hb : b ≤ 2*m) (h₁ : z ≤ b) (h₂ : z ≤ m)
    (h₃ : m-z ≤ 2*m-b) : ∃ x : Index m b, count m b x = z :=
  ⟨⟨z-(b-m),by omega⟩,by change b-m+(z-(b-m)) = z; omega⟩

theorem count_injective (m b : ℕ) : Function.Injective (count m b) := by
  intro x y eq
  exact Fin.ext (Nat.add_left_cancel eq)

theorem coefficient_on_support (m b : ℕ) (hb : b ≤ 2*m) (f g : ℕ → ℚ) :
    (W b f * W (2*m-b) g).coeff m =
    ∑ x : Index m b, (b.choose (count m b x):ℚ)*f (count m b x)*
      (((2*m-b).choose (m-count m b x):ℚ)*g (m-count m b x)) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_W]
  symm
  apply sum_of_injOn (count m b) (count_injective m b).injOn
  · intro x _
    exact mem_range.mpr (by have := (count_bounds m b hb x).2.1; omega)
  · intro z hz missing
    rw [mem_range] at hz
    by_cases h₁ : z ≤ b
    · by_cases h₃ : m-z ≤ 2*m-b
      · obtain ⟨x,hx⟩ := exists_count m b z hb h₁ (by omega) h₃
        exact (missing ⟨x,mem_univ _,hx⟩).elim
      · simp [Nat.choose_eq_zero_of_lt (show 2*m-b < m-z by omega)]
    · simp [Nat.choose_eq_zero_of_lt (show b < z by omega)]
  · intros; rfl

private theorem mass_pos (m : ℕ) : (0:ℚ) < (2*m).choose m := by
  exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)

private theorem pair_reflect (m b : ℕ) (hb : b ≤ 2*m) (i j : Index m b) :
    pair m b (2*m-b) i j = (-1:ℚ)^j.val*((2*m).choose m:ℚ)*
      ∑ x, weight m b x*poly m b i x*poly m b j x := by
  rw [pair,coefficient_on_support m b hb,mul_sum]
  apply sum_congr rfl
  intro x _
  have hx := (count_bounds m b hb x).2.1
  simp only [poly,weight,Nat.cast_sub hb,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hx,Hahn.complement]
  field_simp [(mass_pos m).ne']

theorem norm_pos (m b : ℕ) (hb : b ≤ 2*m) (i : Index m b) : 0 < norm m b i := by
  have pos := pair_sign m b (2*m-b) i.val (by omega) (by have := i.isLt; omega)
  rw [pair_reflect m b hb i i,← mul_assoc,← mul_assoc,← mul_pow] at pos
  simp only [neg_mul_neg,one_mul,one_pow] at pos
  exact pos_of_mul_pos_right pos (mass_pos m).le

@[simp] theorem poly_zero (m b : ℕ) (x : Index m b) : poly m b 0 x = 1 := rfl

@[simp] theorem norm_zero (m b : ℕ) (hb : b ≤ 2*m) : norm m b 0 = 1 := by
  have eq := pair_reflect m b hb 0 0
  rw [show (0 : Index m b).val = 0 by rfl,pair_zero_zero m b _ (by omega)] at eq
  change _ = (-1:ℚ)^0*_ * norm m b 0 at eq
  simp only [pow_zero,one_mul] at eq
  exact (mul_left_cancel₀ (mass_pos m).ne' ((mul_one _).trans eq)).symm

private theorem orth_lt (m b : ℕ) (hb : b ≤ 2*m) (i j : Index m b) (hlt : j < i) :
    ∑ x, weight m b x*poly m b i x*poly m b j x = 0 := by
  have hi := i.isLt
  have z := pair_lt m b (2*m-b) i j (by omega) (by omega) hlt
  rw [pair_reflect m b hb i j] at z
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) (mass_pos m).ne')

theorem orthogonal (m b : ℕ) (hb : b ≤ 2*m) (i j : Index m b) :
    (∑ x, weight m b x*poly m b i x*poly m b j x) = if i=j then norm m b i else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne,← orth_lt m b hb j i h]
    apply sum_congr rfl
    intros; ring
  · simp [norm]
  · rw [if_neg h.ne',orth_lt m b hb i j h]

theorem independent (m b : ℕ) (hb : b ≤ 2*m) : LinearIndependent ℚ (poly m b) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have eq (x : Index m b) : ∑ i, a i * poly m b i x = 0 := by
    simpa [Finset.sum_apply] using congrFun ha x
  have coeff : a j*norm m b j = 0 := by
    calc
      _ = ∑ i, a i*(if i=j then norm m b i else 0) := by simp
      _ = ∑ i, ∑ x, a i*(weight m b x*poly m b i x*poly m b j x) := by
        simp_rw [←orthogonal m b hb,mul_sum]
      _ = ∑ x, weight m b x*(∑ i, a i*poly m b i x)*poly m b j x := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [mul_sum,sum_mul]
        apply sum_congr rfl
        intros; ring
      _ = 0 := by simp [eq]
  exact (mul_eq_zero.mp coeff).resolve_right (norm_pos m b hb j).ne'

/-- The normalized equality kernel for a single cell. -/
theorem diagonal (m b : ℕ) (hb : b ≤ 2*m) (x y : Index m b) :
    (if x=y then (weight m b x)⁻¹ else 0) =
      ∑ i, (norm m b i)⁻¹ * (poly m b i x * poly m b i y) := by
  classical
  let basis := basisOfPiSpaceOfLinearIndependent (independent m b hb)
  have h : ⇑basis = poly m b := coe_basisOfPiSpaceOfLinearIndependent _
  simpa only [h] using diagonal_of_basis basis (weight m b) (fun z => (weight_pos m b hb z).ne')
    (norm m b) (fun i => (norm_pos m b hb i).ne') (by simpa only [h] using orthogonal m b hb) x y

end Kashyap.Orthogonal
