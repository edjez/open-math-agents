import Mathlib

/-! Join two copies of a cubic graph with one degree-two vertex across a bridge.
The projection of cycles follows the bridge-doubling argument in the merged
Erdos64.erdos_64.R3.H2.R1.H1.R2.H1.R1 reduction. -/
namespace Erdos64Double
open SimpleGraph Finset

open Classical in
theorem complete_defect {V : Type*} [Fintype V] (G' : SimpleGraph V)
    [DecidableRel G'.Adj] (a : V) (da : G'.degree a=2)
    (other : ∀ v, v ≠ a → G'.degree v=3) :
    ∃ H : SimpleGraph (V ⊕ V), (∀ x, H.degree x=3) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph m ⊑ G' := by
  classical
  let H : SimpleGraph (V ⊕ V) :=
    { Adj := fun x y => match x, y with
        | Sum.inl u, Sum.inl v => G'.Adj u v
        | Sum.inr u, Sum.inr v => G'.Adj u v
        | Sum.inl u, Sum.inr v => u = a ∧ v = a
        | Sum.inr u, Sum.inl v => u = a ∧ v = a
      symm := ⟨by
        intro x y h
        cases x <;> cases y <;> simp_all [G'.adj_comm]⟩
      loopless := ⟨by
        intro x
        cases x <;> exact G'.loopless.irrefl _⟩ }

  refine ⟨H, ?_, ?_⟩
  · intro x
    have side (u : V) : H.neighborFinset (Sum.inl u) =
        (G'.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (if u=a then {Sum.inr a} else ∅) := by
      ext y
      cases y with
      | inl v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H]
      | inr v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H, eq_comm]
    have side' (u : V) : H.neighborFinset (Sum.inr u) =
        (G'.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩ ∪
          (if u=a then {Sum.inl a} else ∅) := by
      ext y
      cases y with
      | inr v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H]
      | inl v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H, eq_comm]
    rw [←card_neighborFinset_eq_degree]
    cases x with
    | inl u =>
      rw [side]
      by_cases h : u=a
      · subst u; simp [da]
      · simp [h,other u h]
    | inr u =>
      rw [side']
      by_cases h : u=a
      · subst u; simp [da]
      · simp [h,other u h]
  intro m hm found
  obtain ⟨x,c,hc,hlen⟩ := (cycleGraph_isContained_iff hm).mp found
  apply (cycleGraph_isContained_iff hm).mpr
  have hside : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges → y.isLeft = z.isLeft := by
    intro y z w
    induction w with
    | nil => intro _; rfl
    | @cons y1 y2 y3 h12 q ih =>
      intro hno
      have hne : s(y1, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      have hstep : y1.isLeft = y2.isLeft := by
        cases y1 with
        | inl u1 =>
          cases y2 with
          | inl u2 => rfl
          | inr u2 =>
            obtain ⟨rfl, rfl⟩ := h12
            exact (hne rfl).elim
        | inr u1 =>
          cases y2 with
          | inl u2 =>
            obtain ⟨rfl, rfl⟩ := h12
            exact (hne Sym2.eq_swap).elim
          | inr u2 => rfl
      exact hstep.trans (ih hnoq)

  have hb : H.IsBridge s(Sum.inl a,Sum.inr a) := by
    apply isBridge_iff_forall_walk_mem_edges.mpr
    intro w
    by_contra nh
    have eq := hside w nh
    simp at eq
  have hno_bridge := hb.notMem_edges_of_isCycle hc
  have hliftL : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges →
      ∀ u v : V, y = Sum.inl u → z = Sum.inl v →
        ∃ d : G'.Walk u v, d.length = w.length ∧ d.support.map Sum.inl = w.support := by
    intro y z w
    induction w with
    | nil =>
      intro _ u v hu hv
      have huv : u = v := Sum.inl_injective (hu.symm.trans hv)
      subst huv
      exact ⟨.nil, rfl, by simp [hu]⟩
    | @cons y1 y2 y3 h12 q ih =>
      intro hno u v hu hv
      subst hu
      have hne : s(Sum.inl u, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      cases y2 with
      | inl u2 =>
        obtain ⟨d, dlen, dsupp⟩ := ih hnoq u2 v rfl hv
        exact ⟨.cons h12 d, by simp [dlen], by simp [dsupp]⟩
      | inr u2 =>
        obtain ⟨rfl, rfl⟩ := h12
        exact (hne rfl).elim
  have hliftR : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges →
      ∀ u v : V, y = Sum.inr u → z = Sum.inr v →
        ∃ d : G'.Walk u v, d.length = w.length ∧ d.support.map Sum.inr = w.support := by
    intro y z w
    induction w with
    | nil =>
      intro _ u v hu hv
      have huv : u = v := Sum.inr_injective (hu.symm.trans hv)
      subst huv
      exact ⟨.nil, rfl, by simp [hu]⟩
    | @cons y1 y2 y3 h12 q ih =>
      intro hno u v hu hv
      subst hu
      have hne : s(Sum.inr u, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      cases y2 with
      | inl u2 =>
        obtain ⟨rfl, rfl⟩ := h12
        exact (hne Sym2.eq_swap).elim
      | inr u2 =>
        obtain ⟨d, dlen, dsupp⟩ := ih hnoq u2 v rfl hv
        exact ⟨.cons h12 d, by simp [dlen], by simp [dsupp]⟩
  have hcyc_of_map : ∀ {u : V} (f : V → V ⊕ V) (d : G'.Walk u u),
      d.length = c.length → d.support.map f = c.support → d.IsCycle := by
    intro u f d dlen dsupp
    have h3 : 3 ≤ d.length := dlen ▸ hc.three_le_length
    have hnodup : d.support.tail.Nodup := by
      have htail : d.support.tail.map f = c.support.tail := by
        rw [List.map_tail, dsupp]
      exact List.Nodup.of_map f (htail ▸ hc.support_nodup)
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, h3⟩
    cases d with
    | nil => simp at h3
    | cons _ p =>
      rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr ((Walk.isPath_def (p := p)).mpr (by simpa [Walk.support_cons] using hnodup))
  cases x with
  | inl u =>
    obtain ⟨d, dlen, dsupp⟩ := hliftL c hno_bridge u u rfl rfl
    exact ⟨u, d, hcyc_of_map Sum.inl d dlen dsupp, dlen.trans hlen⟩
  | inr u =>
    obtain ⟨d, dlen, dsupp⟩ := hliftR c hno_bridge u u rfl rfl
    exact ⟨u, d, hcyc_of_map Sum.inr d dlen dsupp, dlen.trans hlen⟩


end Erdos64Double
