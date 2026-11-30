import KashyapCounts
import KashyapNetwork
import KashyapOrthogonal
import KashyapSign

/-! Normalization and the sign of local moments at vertices of degree at most three. -/

namespace Kashyap.Vertex

open Finset Polynomial Orthogonal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The distribution of the block counts for a uniform sample of size `m`. -/
noncomputable def localLaw (m : ℕ) (b : V → ℕ) (x : ∀ i, Index m (b i)) : ℚ :=
  (if (∑ i, count m (b i) (x i)) = m then
    ∏ i, ((b i).choose (count m (b i) (x i)) : ℚ)
  else 0) / ((2*m).choose m : ℚ)

private theorem central_pos (m : ℕ) : 0 < ((2*m).choose m : ℚ) :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

private theorem law_coeff (m : ℕ) (b : V → ℕ) (f : V → ℕ → ℚ)
    (cap : ∑ i, b i = 2*m) :
    (∑ x : ∀ i, Index m (b i), localLaw m b x * ∏ i, f i (count m (b i) (x i))) =
      (∏ i, Sampling.W (b i) (f i)).coeff m / ((2*m).choose m : ℚ) := by
  rw [Counts.coeff_prod_W m b f cap, sum_div]
  apply sum_congr rfl
  intro x _
  unfold localLaw
  by_cases hx : (∑ i, count m (b i) (x i)) = m <;>
    simp only [Counts.count, count] at hx ⊢
  · simp only [hx, if_true, prod_mul_distrib]
    ring
  · simp [hx]

/-- The sum of the local probabilities is one. -/
theorem law_norm (m : ℕ) (b : V → ℕ) (cap : ∑ i, b i = 2*m) :
    (∑ x, localLaw m b x) = 1 := by
  simpa [Counts.coeff_prod_W_one m b cap, (central_pos m).ne'] using
    law_coeff m b (fun _ _ => 1) cap

private theorem block_zero (m : ℕ) : Sign.block m 0 0 = 1 := by
  simp [Sign.block, Hahn.H, Counts.W_one]

omit [DecidableEq V] in
private theorem padded_sign (m : ℕ) (b d : V → ℕ) (cap : ∑ i, b i = 2*m)
    (small : Fintype.card V ≤ 3) (hd : ∀ i, d i ≤ b i ∧ d i ≤ m) :
    Sign.Signed (∑ i, d i) ((∏ i, Sign.block m (b i) (d i)).coeff m) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := Fin 3) (by simpa using small)
  let b' : Fin 3 → ℕ := Function.extend e b (fun _ => 0)
  let d' : Fin 3 → ℕ := Function.extend e d (fun _ => 0)
  have at_b (i : V) : b' (e i) = b i := e.injective.extend_apply ..
  have at_d (i : V) : d' (e i) = d i := e.injective.extend_apply ..
  have out (i : Fin 3) (hi : i ∉ univ.map e) : b' i = 0 ∧ d' i = 0 := by
    have h : ¬∃ j, e j = i := by simpa using hi
    exact ⟨Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h⟩
  have cap' : ∑ i, b' i = 2*m := by
    rw [← sum_subset (subset_univ (univ.map e)) (fun i _ hi => (out i hi).1),
      sum_map]
    simpa only [at_b] using cap
  have sum_d : (∑ i, d' i) = ∑ i, d i := by
    rw [← sum_subset (subset_univ (univ.map e)) (fun i _ hi => (out i hi).2), sum_map]
    simp only [at_d]
  have prod_block : (∏ i, Sign.block m (b' i) (d' i)) = ∏ i, Sign.block m (b i) (d i) := by
    rw [← prod_subset (subset_univ (univ.map e)), prod_map]
    · simp only [at_b, at_d]
    · intro i _ hi
      rw [(out i hi).1, (out i hi).2, block_zero]
  have hd' (i : Fin 3) : d' i ≤ b' i ∧ d' i ≤ m := by
    by_cases hi : i ∈ univ.map e
    · obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      simpa only [at_b, at_d] using hd j
    · simp [(out i hi).1, (out i hi).2]
  rw [← sum_d, ← prod_block, Fin.sum_univ_three, Fin.prod_univ_three]
  rw [Fin.sum_univ_three] at cap'
  exact Sign.vertex_sign m (b' 0) (b' 1) (b' 2) (d' 0) (d' 1) (d' 2)
    cap' (hd' 0).1 (hd' 1).1 (hd' 2).1 (hd' 0).2 (hd' 1).2 (hd' 2).2

/-- A vertex with at most three blocks has the prescribed Hahn moment sign. -/
theorem law_sign (m : ℕ) (b : V → ℕ) (d : ∀ i, Index m (b i))
    (cap : ∑ i, b i = 2*m) (small : Fintype.card V ≤ 3) :
    Network.Signed (∑ i, (d i).val)
      (∑ x, localLaw m b x * ∏ i, poly m (b i) (d i) (x i)) := by
  have hd (i : V) : (d i).val ≤ b i ∧ (d i).val ≤ m := by
    have h := (d i).isLt
    omega
  change Network.Signed (∑ i, (d i).val)
    (∑ x, localLaw m b x * ∏ i, Hahn.H (d i).val m (b i) (count m (b i) (x i)))
  rw [law_coeff m b (fun i x => Hahn.H (d i).val m (b i) x) cap]
  have h := padded_sign m b (fun i => (d i).val) cap small hd
  exact ⟨fun h₀ => div_nonneg (h.1 h₀) (central_pos m).le,
    fun h₂ => div_nonpos_of_nonpos_of_nonneg (h.2.1 h₂) (central_pos m).le,
    fun h₁ => by
      change (∏ i, Sign.block m (b i) (d i).val).coeff m / _ = 0
      rw [h.2.2 h₁, zero_div]⟩

end Kashyap.Vertex
