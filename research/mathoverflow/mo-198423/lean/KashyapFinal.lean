import OMAReductions.R_mo_198423_R1
import KashyapIncidence
import KashyapCover
import KashyapGraph

/-! The balanced network bound in the exact statement of H1. -/

open scoped BigOperators

open Kashyap in
theorem OMA.solution : OMA.R_mo_198423_R1.H1 := by
  classical
  intro m n hm _ hmn E Ω _ R S b f margin legal hRS hnd _ hcap hdeg hfeas hcover
  subst n
  let Edge := Incidence.Members R.sum
  let r := Incidence.endpoint (T := R) (U := R.sum) rfl
  let s := Incidence.endpoint (T := S) (U := R.sum) hRS.symm
  let capacity (e : Edge) := b e.val
  have margin_iff {T : Multiset (Multiset E)} (δ : T.sum = R.sum) (z : E → ℕ) (k : ℕ) :
      Graph.Margin (Incidence.endpoint δ) (fun e => z e.val) k ↔
        ∀ t ∈ T, (t.map z).sum = k := by
    change (∀ v : Incidence.Members T,
      (∑ i : Network.Fiber (Incidence.endpoint δ) v, z i.val.val) = k) ↔ _
    constructor
    · intro h t ht
      exact (Incidence.fiber_sum δ hnd ⟨t, ht⟩ z).symm.trans (h ⟨t, ht⟩)
    · intro h v
      exact (Incidence.fiber_sum δ hnd v z).trans (h v.val v.property)
  have hr : Graph.Margin r capacity (2*m) :=
    (margin_iff rfl b (2*m)).mpr (fun t ht => hcap t (Multiset.mem_add.mpr (Or.inl ht)))
  have hs : Graph.Margin s capacity (2*m) :=
    (margin_iff hRS.symm b (2*m)).mpr (fun t ht => hcap t (Multiset.mem_add.mpr (Or.inr ht)))
  have hb (e : Edge) : capacity e ≤ 2*m := by
    have hv := hcap (r e).val (Multiset.mem_add.mpr (Or.inl (r e).property))
    obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem (Incidence.mem_endpoint rfl e)
    change ((r e).val.map b).sum = 2*m at hv
    rw [hu, Multiset.map_cons, Multiset.sum_cons] at hv
    exact (Nat.le_add_right _ _).trans (le_of_eq hv)
  have sr (v : Incidence.Members R) : Fintype.card (Network.Fiber r v) ≤ 3 :=
    (Incidence.fiber_card rfl hnd v).trans_le (hdeg v.val (Multiset.mem_add.mpr (Or.inl v.property)))
  have ss (v : Incidence.Members S) : Fintype.card (Network.Fiber s v) ≤ 3 :=
    (Incidence.fiber_card hRS.symm hnd v).trans_le (hdeg v.val (Multiset.mem_add.mpr (Or.inr v.property)))
  have nonempty (t : Multiset E) (ht : t ∈ R + S) : t ≠ 0 := by
    intro hz
    have h := hcap t ht
    change (t.map b).sum = 2*m at h
    simp only [hz, Multiset.map_zero, Multiset.sum_zero] at h
    omega
  have cardR : Fintype.card (Incidence.Members R) = R.card :=
    Incidence.vertex_card rfl hnd (fun v hv => nonempty v (Multiset.mem_add.mpr (Or.inl hv)))
  have cardS : Fintype.card (Incidence.Members S) = S.card :=
    Incidence.vertex_card hRS.symm hnd (fun v hv => nonempty v (Multiset.mem_add.mpr (Or.inr hv)))
  let Config := ∀ e : Edge, Orthogonal.Index m (capacity e)
  let counts (x : Config) (e : Edge) := Orthogonal.count m (capacity e) (x e)
  let valid (x : Config) := Graph.Margin r (counts x) m ∧ Graph.Margin s (counts x) m
  let weight (x : Config) := ∏ e : Edge, Graph.value m (capacity e) (counts x e)
  have weight_nonneg (x : Config) : 0 ≤ weight x := by
    apply Finset.prod_nonneg
    intro e _
    unfold Graph.value
    positivity
  have represent (i : Ω) (e : Edge) : ∃ x : Orthogonal.Index m (capacity e),
      Orthogonal.count m (capacity e) x = f i e.val := by
    have hv : (r e).val ∈ R + S := Multiset.mem_add.mpr (Or.inl (r e).property)
    exact Cover.exists_entry_index _ m b (f i) (hcap _ hv) ((hfeas i).1 _ hv)
      (fun j hj => (hfeas i).2 j (Incidence.mem_total rfl (r e).property hj))
      (Incidence.mem_endpoint rfl e)
  let enumerate (i : Ω) : Config := fun e => (represent i e).choose
  have enum_counts (i : Ω) (e : Edge) : counts (enumerate i) e = f i e.val :=
    (represent i e).choose_spec
  have covers (x : Config) (hx : valid x) : ∃ i, enumerate i = x := by
    let z (e : E) := if he : e ∈ R.sum then counts x ⟨e, he⟩ else 0
    have hz (e : Edge) : z e.val = counts x e := by simp [z, e.property]
    have hz' : (fun e : Edge => z e.val) = counts x := funext hz
    have hlegal : legal z := by
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases Multiset.mem_add.mp ht with ht | ht
        · have h : Graph.Margin r (fun e => z e.val) m := hz'.symm ▸ hx.1
          exact (margin_iff rfl z m).mp h t ht
        · have h : Graph.Margin s (fun e => z e.val) m := hz'.symm ▸ hx.2
          exact (margin_iff hRS.symm z m).mp h t ht
      · intro e he
        rw [hz ⟨e, he⟩]
        exact (Orthogonal.count_bounds m (b e) (hb ⟨e, he⟩) (x ⟨e, he⟩)).1
    obtain ⟨i, hi⟩ := hcover z hlegal
    refine ⟨i, funext fun e => Orthogonal.count_injective m (capacity e) ?_⟩
    exact (enum_counts i e).trans ((hi e.val e.property).trans (hz e))
  have bound := Graph.bound m capacity r s hb hr hs sr ss
  rw [cardR, cardS] at bound
  refine bound.trans ((Cover.sum_le_of_cover valid weight enumerate weight_nonneg covers).trans_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  change (∏ e : Edge, Graph.value m (capacity e) (counts (enumerate i) e)) = _
  simp only [enum_counts, capacity]
  exact Incidence.members_prod R.sum hnd (fun e => Graph.value m (b e) (f i e))
