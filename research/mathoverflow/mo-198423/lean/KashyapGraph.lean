import KashyapVertex

/-! The balanced matrix inequality in the finite-edge formulation. -/
namespace Kashyap.Graph
open Finset Orthogonal Network

def Margin {E V : Type*} [Fintype E] [DecidableEq V] (q : E → V) (z : E → ℕ) (m : ℕ) : Prop :=
  ∀ v, (∑ i : Fiber q v, z i.1) = m

def value (m b z : ℕ) : ℚ :=
  ((2*m).choose m:ℚ)*(b.choose z:ℚ)/((2*m-b).choose (m-z):ℚ)

section
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

noncomputable def side (m : ℕ) (b : E → ℕ) (q : E → V) (x : ∀ e, Index m (b e)) : ℚ :=
  law q (fun v => Vertex.localLaw m (fun i : Fiber q v => b i.1)) x

private theorem side_sum (m : ℕ) (b : E → ℕ) (q : E → V) (cap : Margin q b (2*m)) :
    (∑ x, side m b q x) = 1 := by
  unfold side
  rw [sum_law]
  simp [Vertex.law_norm m _ (cap _)]

private theorem side_signed (m : ℕ) (b : E → ℕ) (q : E → V) (cap : Margin q b (2*m))
    (small : ∀ v, Fintype.card (Fiber q v) ≤ 3) (d : ∀ e, Index m (b e)) :
    Signed (∑ e, (d e).val) (moment (side m b q) (fun e => poly m (b e)) d) := by
  apply signed_moment q (fun v => Vertex.localLaw m (fun i : Fiber q v => b i.1))
    (fun e => poly m (b e)) (fun _ i => i.val)
  exact fun v => Vertex.law_sign m _ (fun i : Fiber q v => d i.1) (cap v) (small v)

omit [DecidableEq E] in
open Classical in
private theorem side_eq (m : ℕ) (b : E → ℕ) (q : E → V) (x : ∀ e, Index m (b e)) :
    side m b q x =
    (if Margin q (fun e => count m (b e) (x e)) m then
      ∏ e, ((b e).choose (count m (b e) (x e)):ℚ) else 0) /
        ((2*m).choose m:ℚ)^(Fintype.card V) := by
  classical
  unfold side law Vertex.localLaw
  rw [prod_div_distrib]
  simp only [prod_const, card_univ]
  by_cases h : Margin q (fun e => count m (b e) (x e)) m
  · rw [if_pos h]
    simp only [h _, if_true]
    rw [Fintype.prod_fiberwise q (fun e => ((b e).choose (count m (b e) (x e)):ℚ))]
  · rw [if_neg h]
    obtain ⟨v,hv⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ v) (if_neg hv)]

end

private theorem cell_identity (m b : ℕ) (hb : b ≤ 2*m) (x : Index m b) :
    (b.choose (count m b x):ℚ)*(b.choose (count m b x):ℚ)*(weight m b x)⁻¹ =
    value m b (count m b x) := by
  have h := count_bounds m b hb x
  have num : (b.choose (count m b x):ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h.1).ne'
  have den : ((2*m-b).choose (m-count m b x):ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h.2.2).ne'
  have pos : ((2*m).choose m:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show m ≤ 2*m by omega)).ne'
  unfold weight value
  field_simp

open Classical in
theorem bound {E R S : Type*} [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]
    [Fintype S] [DecidableEq S]
    (m : ℕ) (b : E → ℕ) (r : E → R) (s : E → S) (hb : ∀ e, b e ≤ 2*m)
    (hr : Margin r b (2*m)) (hs : Margin s b (2*m))
    (sr : ∀ v, Fintype.card (Fiber r v) ≤ 3) (ss : ∀ v, Fintype.card (Fiber s v) ≤ 3) :
    ((2*m).choose m:ℚ)^(Fintype.card R+Fintype.card S) ≤
      ∑ x : ∀ e, Index m (b e),
        if Margin r (fun e => count m (b e) (x e)) m ∧ Margin s (fun e => count m (b e) (x e)) m
        then ∏ e, value m (b e) (count m (b e) (x e)) else 0 := by
  classical
  let C : ℚ := (2*m).choose m
  have hc : 0 < C := by dsimp [C]; exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  have lower := collision_ge_one (side m b r) (side m b s) (fun e => weight m (b e))
    (fun e => poly m (b e)) (fun e i => (norm m (b e) i)⁻¹)
    (fun e i => (inv_pos.mpr (norm_pos m (b e) (hb e) i)).le)
    (fun _ => 0) (side_sum m b r hr) (side_sum m b s hs)
    (fun e => by simp [norm_zero m (b e) (hb e)])
    (fun e => poly_zero m (b e)) (fun e => diagonal m (b e) (hb e))
    (fun d => paired (side_signed m b r hr sr d) (side_signed m b s hs ss d))
  have result := mul_le_mul_of_nonneg_left lower
    (pow_nonneg hc.le (Fintype.card R+Fintype.card S))
  rw [mul_one, mul_sum] at result
  refine result.trans_eq (sum_congr rfl ?_)
  intro x _
  rw [side_eq, side_eq]
  by_cases row : Margin r (fun e => count m (b e) (x e)) m
  · by_cases col : Margin s (fun e => count m (b e) (x e)) m
    · rw [if_pos row, if_pos col, if_pos ⟨row,col⟩]
      let n (e : E) : ℚ := (b e).choose (count m (b e) (x e))
      let t (e : E) : ℚ := (weight m (b e) (x e))⁻¹
      change C^(_+_) * (((∏ e, n e)/C^_) * ((∏ e, n e)/C^_) * ∏ e, t e) = _
      calc
        _ = (∏ e, n e)*(∏ e, n e)*∏ e, t e := by rw [pow_add]; field_simp [hc.ne']
        _ = ∏ e, n e*n e*t e := by simp only [prod_mul_distrib]
        _ = _ := prod_congr rfl (fun e _ => cell_identity m (b e) (hb e) (x e))
    · simp [col]
  · simp [row]

end Kashyap.Graph
