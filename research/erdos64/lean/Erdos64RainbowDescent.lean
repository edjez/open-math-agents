import Erdos64RainbowAlgebra
import Erdos64MixedIncidence
import Erdos64TightDescent

/-!
# Descent from left-cubic incidence graphs with two excess right vertices

A rainbow coloring lets us project the incidence graph onto two color classes.
We complete the new left class to degree three with leaves and repeat on
strictly fewer left vertices.
-/

namespace Erdos64RainbowDescent

open SimpleGraph Finset Erdos64Parity Erdos64Syndrome
open scoped Classical
universe u

private def addLeaves {A B D : Type*} (b : A → B → Prop) (owner : D → A)
    (x : A) : B ⊕ D → Prop := Sum.elim (b x) (fun d => x = owner d)

/-- Every copy of a cycle in the graph with new leaves avoids all leaves. -/
private theorem strip_leaves {A B D : Type*} (b : A → B → Prop) (owner : D → A)
    {m : ℕ} (hm : 3 ≤ m) (hc : cycleGraph m ⊑ incidenceGraph (addLeaves b owner)) :
    cycleGraph m ⊑ incidenceGraph b := by
  classical
  obtain ⟨c⟩ := hc
  let inc : A ⊕ B → A ⊕ (B ⊕ D) := Sum.map id Sum.inl
  have only (d : D) {z} (h : (incidenceGraph (addLeaves b owner)).Adj
      (Sum.inr (Sum.inr d)) z) : z = Sum.inl (owner d) := by
    cases z with
    | inl x => exact congrArg Sum.inl h
    | inr y => exact h.elim
  have inside (i : Fin m) : ∃ x, inc x = c i := by
    cases h : c i with
    | inl x => exact ⟨Sum.inl x, rfl⟩
    | inr z =>
      cases z with
      | inl y => exact ⟨Sum.inr y, rfl⟩
      | inr d =>
        have two : (cycleGraph m).degree i = 2 := by
          obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hm
          rw [Nat.add_comm] at hn
          subst m
          exact cycleGraph_degree_three_le
        obtain ⟨j, hj, k, hk, diff⟩ := Finset.one_lt_card.mp
          (show 1 < ((cycleGraph m).neighborFinset i).card by rw [card_neighborFinset_eq_degree, two]; decide)
        have hj' := c.toHom.map_rel' (((cycleGraph m).mem_neighborFinset _ _).mp hj)
        have hk' := c.toHom.map_rel' (((cycleGraph m).mem_neighborFinset _ _).mp hk)
        change (incidenceGraph (addLeaves b owner)).Adj (c i) (c j) at hj'
        change (incidenceGraph (addLeaves b owner)).Adj (c i) (c k) at hk'
        rw [h] at hj' hk'
        exact (diff (c.injective ((only d hj').trans (only d hk').symm))).elim
  choose f hf using inside
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j h
    have old := c.toHom.map_rel' h
    change (incidenceGraph (addLeaves b owner)).Adj (c i) (c j) at old
    rw [← hf i, ← hf j] at old
    cases hi : f i <;> cases hj : f j <;> rw [hi, hj] at old <;> exact old
  · intro i j h
    exact c.injective ((hf i).symm.trans ((congrArg inc h).trans (hf j)))

private theorem projection_lifts {L R A B : Type*} (a : L → R → Prop)
    (f : L → A) (g : L → B) (p : A → R) (q : B → R)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (sep : ∀ x y, p x ≠ q y) (hf : ∀ l, a l (p (f l))) (hg : ∀ l, a l (q (g l))) :
    ∀ m, 3 ≤ m → cycleGraph m ⊑ incidenceGraph (fun x y => ∃ l, f l = x ∧ g l = y) →
      cycleGraph (2*m) ⊑ incidenceGraph a := by
  let label : A ⊕ B → R := Sum.elim p q
  have injective : Function.Injective label := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (hp h)
    · exact (sep _ _ h).elim
    · exact (sep _ _ h.symm).elim
    · exact congrArg Sum.inr (hq h)
  let hit (z : A ⊕ B) (l : L) : Prop := Sum.elim (fun x => f l = x) (fun y => g l = y) z
  apply Erdos64TightDescent.lift_edge_witnesses (fun z => Sum.inr (label z)) Sum.inl
    (Sum.inr_injective.comp injective) Sum.inl_injective (fun _ _ h => by cases h) hit
  · rintro (x | x) (y | y) h
    · exact h.elim
    · exact h
    · exact h.imp (fun _ h' => h'.symm)
    · exact h.elim
  · rintro (x | x) (y | y) l e hx hy (z | z) hz
    · exact e.elim
    · exact e.elim
    · exact Or.inl (congrArg Sum.inl (hz.symm.trans hx))
    · exact Or.inr (congrArg Sum.inr (hz.symm.trans hy))
    · exact Or.inr (congrArg Sum.inl (hz.symm.trans hy))
    · exact Or.inl (congrArg Sum.inr (hz.symm.trans hx))
    · exact e.elim
    · exact e.elim
  · rintro (x | x) l h
    · exact (show f l = x from h) ▸ hf l
    · exact (show g l = x from h) ▸ hg l

/-- Each fiber over a projected vertex has distinct opposite endpoints. -/
private theorem projected_degree {L A B : Type*} [Fintype L] [Fintype A] [Fintype B]
    (f : L → A) (g : L → B) (pair : Function.Injective (fun l => (f l, g l))) (x : A) :
    (univ.filter (fun y => ∃ l, f l = x ∧ g l = y)).card =
      (univ.filter (fun l => f l = x)).card := by
  classical
  symm
  apply Finset.card_bij (fun l _ => g l)
  · intro l h
    exact mem_filter.mpr ⟨mem_univ _, l, (mem_filter.mp h).2, rfl⟩
  · intro l hl l' hl' e
    exact pair (Prod.ext ((mem_filter.mp hl).2.trans (mem_filter.mp hl').2.symm) e)
  · intro y hy
    obtain ⟨l, hl, e⟩ := (mem_filter.mp hy).2
    exact ⟨l, mem_filter.mpr ⟨mem_univ _, hl⟩, e⟩

private theorem pad_projection {A B : Type u} [Fintype A] [Fintype B]
    (b : A → B → Prop)
    (left : ∀ x, (univ.filter (b x)).card ≤ 3)
    (right : ∀ y, (univ.filter (fun x => b x y)).card ≤ 3) :
    ∃ (R' : Type u) (_ : Fintype R') (a' : A → R' → Prop) (_ : DecidableRel a'),
      (∀ x, (univ.filter (a' x)).card = 3) ∧
      (∀ y, (univ.filter (fun x => a' x y)).card ≤ 3) ∧
      Fintype.card R' + ∑ x, (univ.filter (b x)).card =
        Fintype.card B + 3 * Fintype.card A ∧
      (∀ m, 3 ≤ m → cycleGraph m ⊑ incidenceGraph a' → cycleGraph m ⊑ incidenceGraph b) := by
  classical
  let d (x : A) := (univ.filter (b x)).card
  let D := (x : A) × Fin (3 - d x)
  let own : D → A := Sigma.fst
  let a' := addLeaves b own
  refine ⟨B ⊕ D, inferInstance, a', fun _ _ => Classical.propDecidable _, ?_, ?_, ?_,
    fun _ hm hc => strip_leaves b own hm hc⟩
  · intro x
    have fiber : Fintype.card {l : D // x = own l} = 3 - d x := by
      let e : {l : D // x = own l} ≃ Fin (3 - d x) := {
        toFun := fun ⟨⟨_, t⟩, h⟩ => h.symm ▸ t
        invFun := fun t => ⟨⟨x, t⟩, rfl⟩
        left_inv := by rintro ⟨⟨y,t⟩, h⟩; change x = y at h; subst y; rfl
        right_inv := fun _ => rfl }
      exact (Fintype.card_congr e).trans (Fintype.card_fin _)
    have count := Fintype.card_congr (Equiv.subtypeSum (p := a' x))
    rw [Fintype.card_sum] at count
    have old : Fintype.card {y : B // a' x (.inl y)} = d x := by
      change Fintype.card {y : B // b x y} = _
      exact Fintype.card_subtype _
    rw [old, show Fintype.card {z : D // a' x (.inr z)} = _ from fiber,
      Fintype.card_subtype] at count
    exact count.trans (Nat.add_sub_of_le (left x))
  · rintro (y | l)
    · exact right y
    · change (univ.filter (fun x => x = own l)).card ≤ 3
      rw [show univ.filter (fun x : A => x = own l) = {own l} by ext; simp]
      simp
  · change Fintype.card (B ⊕ D) + ∑ x, d x = _
    rw [Fintype.card_sum]
    have total : Fintype.card D + ∑ x, d x = 3 * Fintype.card A := by
      change Fintype.card ((x : A) × Fin (3 - d x)) + ∑ x, d x = _
      simp only [Fintype.card_sigma, Fintype.card_fin, ← sum_add_distrib]
      calc
        _ = ∑ _x : A, 3 := sum_congr rfl (fun x _ => Nat.sub_add_cancel (left x))
        _ = _ := by simp [Nat.mul_comm]
    omega

set_option maxHeartbeats 1200000 in
private theorem rainbow_step {L R : Type u} [Fintype L] [Fintype R] (a : L → R → Prop)
    [DecidableRel a] (right : ∀ r, (univ.filter (fun l => a l r)).card ≤ 3)
    (hsize : 2 ≤ Fintype.card L) (color : R → Fin 3)
    (total : Fintype.card R = Fintype.card L + 2)
    (rainbow : ∀ l i, ∃! r, a l r ∧ color r = i)
    (no4 : ¬cycleGraph 4 ⊑ incidenceGraph a) :
    ∃ (A B : Type u) (_ : Fintype A) (_ : Fintype B) (b : A → B → Prop) (_ : DecidableRel b),
      2 ≤ Fintype.card A ∧ Fintype.card A < Fintype.card L ∧
      Fintype.card B ≤ Fintype.card A + 2 ∧
      (∀ x, (univ.filter (b x)).card = 3) ∧
      (∀ y, (univ.filter (fun x => b x y)).card ≤ 3) ∧
      (∀ m, 3 ≤ m → cycleGraph m ⊑ incidenceGraph b → cycleGraph (2*m) ⊑ incidenceGraph a) := by
  classical
  let V (i : Fin 3) := {r : R // color r = i}
  let v (i : Fin 3) := Fintype.card (V i)
  let e (i : Fin 3) (l : L) : V i := ⟨(rainbow l i).choose, (rainbow l i).choose_spec.1.2⟩
  have adj (i : Fin 3) (l : L) : a l (e i l).val := (rainbow l i).choose_spec.1.1
  have sep {i j : Fin 3} (diff : i ≠ j) (x : V i) (y : V j) : x.val ≠ y.val := by
    intro h
    exact diff (x.prop.symm.trans ((congrArg color h).trans y.prop))
  have pair {i j : Fin 3} (diff : i ≠ j) : Function.Injective (fun l => (e i l, e j l)) := by
    intro l t same
    by_contra distinct
    have hi : (e i l).val = (e i t).val := congrArg Subtype.val (Prod.mk.inj same).1
    have hj : (e j l).val = (e j t).val := congrArg Subtype.val (Prod.mk.inj same).2
    exact no4 (square_of_four (G := incidenceGraph a) (a := Sum.inl l) (b := Sum.inr (e i l).val)
      (c := Sum.inl t) (d := Sum.inr (e j l).val) (adj i l) (hi ▸ adj i t)
      (hj ▸ adj j t) (adj j l) (fun h => distinct (Sum.inl.inj h))
      (fun h => sep diff _ _ (Sum.inr.inj h)))
  have fiber (i : Fin 3) (x : V i) : (univ.filter (fun l => e i l = x)).card ≤ 3 := by
    apply le_trans _ (right x.val)
    apply card_le_card
    intro l hl
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2 ▸ adj i l⟩
  obtain ⟨i, _, least⟩ := univ.exists_min_image v univ_nonempty
  let j := i+1
  let k := i+2
  have ij : i ≠ j := by fin_cases i <;> decide
  have ik : i ≠ k := by fin_cases i <;> decide
  have totalV : v i + v j + v k = Fintype.card R := by
    have partition := Fintype.card_congr (Equiv.sigmaFiberEquiv color)
    rw [Fintype.card_sigma] at partition
    change ∑ t : Fin 3, v t = _ at partition
    simp only [Fin.sum_univ_three] at partition
    fin_cases i <;> dsimp [j, k] <;> omega
  have aMin := least j (mem_univ j)
  have aMin' := least k (mem_univ k)
  have smaller : v i < Fintype.card L := by omega
  have two : 2 ≤ v i := by
    by_contra! tiny
    let : Subsingleton (V i) := Fintype.card_le_one_iff_subsingleton.mp (show v i ≤ 1 by omega)
    have inj (t : Fin 3) (it : i ≠ t) : Function.Injective (e t) := by
      intro l l' h
      exact pair it (Prod.ext (Subsingleton.elim _ _) h)
    have mJ := Fintype.card_le_of_injective _ (inj j ij)
    have mK := Fintype.card_le_of_injective _ (inj k ik)
    have lne : Nonempty L := Fintype.card_pos_iff.mp (by omega)
    have pos : 0 < v i := Fintype.card_pos_iff.mpr ⟨e i lne.some⟩
    change Fintype.card L ≤ v j at mJ
    change Fintype.card L ≤ v k at mK
    omega
  let b (x : V i) (y : V j) : Prop := ∃ l, e i l = x ∧ e j l = y
  let : DecidableRel b := fun _ _ => Classical.propDecidable _
  have leftDegree (x : V i) : (univ.filter (b x)).card = (univ.filter (fun l => e i l = x)).card := by
    convert! projected_degree (e i) (e j) (pair ij) x using 2 <;> apply Finset.ext <;> intro z <;> simp only [mem_filter, mem_univ, true_and, b]
  have rightDegree (y : V j) : (univ.filter (fun x => b x y)).card ≤ 3 := by
    have sw : (univ.filter (fun x => b x y)) = univ.filter (fun x => ∃ l, e j l = y ∧ e i l = x) := by
      exact filter_congr (fun _ _ => exists_congr (fun _ => and_comm))
    rw [sw]
    apply le_trans _ (fiber j y)
    apply le_of_eq
    convert! projected_degree (e j) (e i) (pair ij.symm) y using 2 <;> apply Finset.ext <;> intro z <;> simp only [mem_filter, mem_univ, true_and]
  obtain ⟨B, fB, a', da', hl, hr, count, prune⟩ := pad_projection b
    (fun x => (leftDegree x).le.trans (fiber i x)) rightDegree
  have sum : ∑ x : V i, (univ.filter (b x)).card = Fintype.card L := by
    simp only [leftDegree]
    simpa using sum_card_fiberwise_eq_card_filter (univ : Finset L) (univ : Finset (V i)) (e i)
  rw [sum] at count
  change Fintype.card B + Fintype.card L = v j + 3 * v i at count
  refine ⟨V i, B, inferInstance, fB, a', da', two, smaller, (by change _ ≤ v i + 2; omega), hl, hr, ?_⟩
  intro m hm hc
  exact projection_lifts a (e i) (e j) Subtype.val Subtype.val Subtype.val_injective
    Subtype.val_injective (sep ij) (adj i) (adj j) m hm (prune _ hm hc)

/-- A dyadic-free cubic graph with the specified upper bound on its order. -/
def CubicWitness (limit : ℕ) : Prop :=
  ∃ (W : Type u) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
    Nonempty W ∧ Fintype.card W ≤ limit ∧ (∀ x, Q.degree x = 3) ∧
      (∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ Q)

private theorem descend (n : ℕ) : ∀ {L R : Type u} [Fintype L] [Fintype R]
    (a : L → R → Prop) [DecidableRel a],
    Fintype.card L = n → 2 ≤ n → Fintype.card R ≤ n + 2 →
    (∀ l, (univ.filter (a l)).card = 3) →
    (∀ r, (univ.filter (fun l => a l r)).card ≤ 3) →
    (∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ incidenceGraph a) → CubicWitness.{u} (2*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L R fl fr a da hn hn2 hsize left right bad
    classical
    rcases Erdos64RainbowAlgebra.small_syndrome_or_rainbow a left (by omega) (by omega) with
      ⟨S, ne, synd⟩ | ⟨color, size, rainbow⟩
    · have : Nonempty L := ⟨ne.choose⟩
      have atMost : (syndrome a S).card ≤ 1 := by
        rcases synd with h | ⟨r, h⟩ <;> simp [h]
      rw [← hn]
      exact Erdos64MixedIncidence.cubic_of_small_syndrome a a (fun _ _ h => h)
        ⟨S, ne, atMost⟩ left right bad
    · obtain ⟨A, B, fa, fb, b, db, htwo, hlt, rows, ldeg, rdeg, lift⟩ :=
        rainbow_step a right (by omega) color size rainbow (bad 2 (by decide))
      have bad' (k : ℕ) (hk : 2 ≤ k) (hc : cycleGraph (2^k) ⊑ incidenceGraph b) : False := by
        apply bad (k+1) (by omega)
        rw [pow_succ, Nat.mul_comm]
        exact lift _ ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)) hc
      obtain ⟨W, fw, Q, dq, ne, bound, reg, noCycles⟩ :=
        ih (Fintype.card A) (by omega) b rfl htwo rows ldeg rdeg bad'
      exact ⟨W, fw, Q, dq, ne, by omega, reg, noCycles⟩

/-- Two excess right vertices suffice for descent, provided there are at least two left vertices. -/
theorem cubic_of_two_surplus {L R : Type u} [Fintype L] [Fintype R] (a : L → R → Prop)
    [DecidableRel a] (two : 2 ≤ Fintype.card L) (rows : Fintype.card R ≤ Fintype.card L + 2)
    (left : ∀ l, (univ.filter (a l)).card = 3)
    (right : ∀ r, (univ.filter (fun l => a l r)).card ≤ 3)
    (bad : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ incidenceGraph a) :
    CubicWitness.{u} (2 * Fintype.card L) :=
  descend _ a rfl two rows left right bad

end Erdos64RainbowDescent
