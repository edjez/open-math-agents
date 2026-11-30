import KashyapExpansion

/-! Factor signed local moments across the vertices of a finite bipartite network. -/
namespace Kashyap.Network
open Finset

/-- Coordinates on the edges adjoining a vertex. -/
abbrev Fiber {E V : Type*} (q : E → V) (v : V) := {e : E // q e = v}

def partitionEquiv {E V : Type*} (q : E → V) (X : E → Type*) :
    (∀ e, X e) ≃ (∀ v, ∀ i : Fiber q v, X i.1) where
  toFun x _ i := x i.1
  invFun y e := y (q e) ⟨e,rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext v i
    rcases i with ⟨i,rfl⟩
    rfl

section Partition
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  {X : E → Type*} [∀ e, Fintype (X e)]
  (q : E → V) (w : ∀ v, (∀ i : Fiber q v, X i.1) → ℚ)

noncomputable def law (x : ∀ e, X e) : ℚ :=
  ∏ v, w v (fun i => x i.1)

theorem sum_law : (∑ x, law q w x) = ∏ v, ∑ y, w v y := by
  classical
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (partitionEquiv q X) _ _ (fun _ => rfl)

theorem moment_partition {D : E → Type*} [∀ e, Fintype (D e)]
    (p : ∀ e, D e → X e → ℚ) (d : ∀ e, D e) :
    moment (law q w) p d =
    ∏ v, ∑ y : ∀ i : Fiber q v, X i.1,
      w v y * ∏ i : Fiber q v, p i.1 (d i.1) (y i) := by
  classical
  rw [← sum_law q (fun v y => w v y * ∏ i : Fiber q v, p i.1 (d i.1) (y i))]
  unfold moment
  apply sum_congr rfl
  intro x _
  unfold law
  rw [prod_mul_distrib, Fintype.prod_fiberwise q (fun e => p e (d e) (x e))]
end Partition

def Signed (n : ℕ) (x : ℚ) : Prop :=
  (n % 4 = 0 → 0 ≤ x) ∧ (n % 4 = 2 → x ≤ 0) ∧ (n % 2 = 1 → x = 0)

theorem signed_mul {a b : ℕ} {x y : ℚ} (hx : Signed a x) (hy : Signed b y) :
    Signed (a+b) (x*y) := by
  obtain ⟨ha,ha',hao⟩ := hx
  obtain ⟨hb,hb',hbo⟩ := hy
  by_cases ao : a%2=1
  · simp [Signed,hao ao]
  by_cases bo : b%2=1
  · simp [Signed,hbo bo]
  have ac : a%4=0 ∨ a%4=2 := by omega
  have bc : b%4=0 ∨ b%4=2 := by omega
  rcases ac with ac | ac <;> rcases bc with bc | bc <;> refine ⟨?_,?_,?_⟩
  all_goals intro hn
  all_goals first
    | (exfalso; omega)
    | exact mul_nonneg (ha ac) (hb bc)
    | exact mul_nonneg_of_nonpos_of_nonpos (ha' ac) (hb' bc)
    | exact mul_nonpos_of_nonneg_of_nonpos (ha ac) (hb' bc)
    | exact mul_nonpos_of_nonpos_of_nonneg (ha' ac) (hb bc)

theorem signed_prod {V : Type*} (s : Finset V) (deg : V → ℕ) (f : V → ℚ)
    (h : ∀ v ∈ s, Signed (deg v) (f v)) : Signed (∑ v ∈ s, deg v) (∏ v ∈ s, f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Signed]
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact signed_mul (h a (mem_insert_self ..)) (ih (fun v hv => h v (mem_insert_of_mem hv)))

theorem paired {d : ℕ} {x y : ℚ} (hx : Signed d x) (hy : Signed d y) : 0 ≤ x*y := by
  by_cases odd : d%2=1
  · simp [hx.2.2 odd]
  by_cases four : d%4=0
  · exact mul_nonneg (hx.1 four) (hy.1 four)
  have two : d%4=2 := by omega
  exact mul_nonneg_of_nonpos_of_nonpos (hx.2.1 two) (hy.2.1 two)

theorem signed_moment {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {X D : E → Type*} [∀ e, Fintype (X e)] [∀ e, Fintype (D e)]
    (q : E → V) (w : ∀ v, (∀ i : Fiber q v, X i.1) → ℚ)
    (p : ∀ e, D e → X e → ℚ) (deg : ∀ e, D e → ℕ) (d : ∀ e, D e)
    (h : ∀ v, Signed (∑ i : Fiber q v, deg i.1 (d i.1))
      (∑ y : ∀ i : Fiber q v, X i.1, w v y * ∏ i : Fiber q v, p i.1 (d i.1) (y i))) :
    Signed (∑ e, deg e (d e)) (moment (law q w) p d) := by
  rw [moment_partition, ← Fintype.sum_fiberwise q (fun e => deg e (d e))]
  exact signed_prod univ _ _ (fun v _ => h v)

end Kashyap.Network
