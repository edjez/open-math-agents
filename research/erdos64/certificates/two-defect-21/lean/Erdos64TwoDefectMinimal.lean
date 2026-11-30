import Erdos64TwoDefectSeed

namespace Erdos64TwoDefectChecker
open Finset SimpleGraph Erdos64SmallEnumeration
open scoped Classical
universe u

private def Safe {V : Type u} (G : SimpleGraph V) :=
  ¬ (cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G)

private theorem Safe.sub {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (safe : Safe G) (sub : H ⊑ G) : Safe H := by
  rintro (h | h | h)
  · exact safe (.inl (h.trans sub))
  · exact safe (.inr (.inl (h.trans sub)))
  · exact safe (.inr (.inr (h.trans sub)))

private structure BadGraph {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) : Prop where
  large : 3 ≤ Fintype.card V
  small : Fintype.card V ≤ 21
  cap : D.card ≤ 2
  normal : ∀ w ∉ D, 3 ≤ G.degree w
  safe : Safe G

private def BadAt (n e : ℕ) : Prop := ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V)
  (_ : DecidableRel G.Adj) (D : Finset V), BadGraph G D ∧ Fintype.card V = n ∧ G.edgeFinset.card = e

private structure Critical {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) : Prop extends BadGraph G D where
  proper : ∀ (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj], 3 ≤ Fintype.card C → Fintype.card C < Fintype.card V →
    ∀ (E : Finset V), E.card ≤ 2 → (∀ w : C, w.val ∉ E → 3 ≤ (G.induce C).degree w) → False
  high : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3

private theorem critical_of_bad (bad : ¬TwoDefectClaim.{u}) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (D : Finset V), Critical G D := by
  classical
  have someOrder : ∃ n e, BadAt.{u} n e := by
    by_contra none
    apply bad
    intro V fin G dec D large small cap _ ordinary
    by_contra badCycle
    exact none ⟨_,_,V,fin,G,dec,D,⟨large,small,cap,ordinary,badCycle⟩,rfl,rfl⟩
  let n := Nat.find someOrder
  have someSize : ∃ e, BadAt.{u} n e := Nat.find_spec someOrder
  obtain ⟨V,fin,G,dec,D,bg,order,size⟩ := Nat.find_spec someSize
  refine ⟨V,fin,G,dec,D,bg,?_,?_⟩
  · intro C fc dc large smaller E cap away
    let marks : Finset C := univ.filter (fun v => v.val ∈ E)
    have bound : marks.card ≤ E.card := by
      apply card_le_card_of_injOn Subtype.val (fun y h => (mem_filter.mp h).2)
      exact fun a _ b _ eq => Subtype.ext eq
    apply Nat.find_min someOrder (order ▸ smaller)
    refine ⟨_,C,inferInstance,G.induce C,inferInstance,marks,
      ⟨large,smaller.le.trans bg.small,bound.trans cap,?_, bg.safe.sub (Embedding.induce C).isContained⟩,
      rfl,rfl⟩
    intro v hv
    exact away v (fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩))
  · intro a b edge
    by_contra! high
    let H := G.deleteEdges {s(a,b)}
    have rows (v : V) : H.neighborFinset v =
        if v = a then (G.neighborFinset v).erase b else
        if v = b then (G.neighborFinset v).erase a else G.neighborFinset v := by
      ext z
      split_ifs <;> simp only [H,mem_neighborFinset,deleteEdges_adj,Set.mem_singleton_iff,
        Sym2.eq_iff,mem_erase] <;> grind
    have erased : H.edgeFinset = G.edgeFinset.erase s(a,b) := by
      ext z
      simp [H,edgeSet_deleteEdges,and_comm]
    have less : H.edgeFinset.card < Nat.find someSize := by
      rw [erased,←size]
      exact card_erase_lt_of_mem (G.mem_edgeFinset.mpr edge)
    apply Nat.find_min someSize less
    refine ⟨V,fin,H,inferInstance,D,⟨bg.large,bg.small,bg.cap,?_,
      bg.safe.sub (IsContained.of_le (G.deleteEdges_le _))⟩,order,rfl⟩
    intro v outside
    rw [←H.card_neighborFinset_eq_degree,rows]
    split_ifs with va vb
    · subst v
      rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr edge),card_neighborFinset_eq_degree]
      omega
    · subst v
      rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr edge.symm),card_neighborFinset_eq_degree]
      omega
    · rw [card_neighborFinset_eq_degree]
      exact bg.normal v outside

private theorem card_without {V : Type u} [Fintype V] (a : V) :
    Fintype.card {v : V // v ≠ a} = Fintype.card V - 1 := by
  classical
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]

private theorem loss {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Set V) (v : C) (T : Finset V) (cover : ∀ w, G.Adj v.val w → w ∉ C → w ∈ T) :
    G.degree v.val ≤ (G.induce C).degree v + T.card := by
  classical
  have keep := congrArg Finset.card (G.map_neighborFinset_induce v)
  rw [card_map,card_neighborFinset_eq_degree] at keep
  have sub : G.neighborFinset v.val ⊆ (G.neighborFinset v.val ∩ C.toFinset) ∪ T := by
    intro w hw
    by_cases hc : w ∈ C
    · exact mem_union_left _ (mem_inter.mpr ⟨hw,Set.mem_toFinset.mpr hc⟩)
    · exact mem_union_right _ (cover w ((G.mem_neighborFinset ..).mp hw) hc)
  have bound := (card_le_card sub).trans (card_union_le ..)
  simpa only [card_neighborFinset_eq_degree,←keep] using bound

private theorem min_two {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Finset V} (c : Critical G D) (v : V) : 2 ≤ G.degree v := by
  classical
  by_contra! low
  have marked : v ∈ D := by by_contra h; have := c.normal v h; omega
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show D.card < (univ : Finset V).card by rw [card_univ]; have := c.large; have := c.cap; omega)
  have order := (c.normal z hz).trans_lt (G.degree_lt_card_verts z)
  let C : Set V := {x | x ≠ v}
  have sz : Fintype.card C = Fintype.card V - 1 := card_without v
  let E := D.erase v ∪ G.neighborFinset v
  apply c.proper C (by omega) (by omega) E
  · have bound := card_union_le (D.erase v) (G.neighborFinset v)
    rw [card_erase_of_mem marked,card_neighborFinset_eq_degree] at bound
    have := c.cap
    change (D.erase v ∪ G.neighborFinset v).card ≤ 2
    omega
  · intro x hx
    have hn : x.val ∉ D := fun h => hx (mem_union_left _ (mem_erase.mpr ⟨x.prop,h⟩))
    have no : ¬G.Adj x.val v :=
      fun h => hx (mem_union_right _ ((G.mem_neighborFinset ..).mpr h.symm))
    have keep : G.neighborSet x.val ⊆ C := fun w hw e => no (e ▸ hw)
    rw [degree_induce_of_neighborSet_subset keep]
    exact c.normal _ hn


private theorem critical_near {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Finset V} (c : Critical G D) (r s : V) (dr : G.degree r = 2)
    (normal : ∀ x, x ≠ r → x ≠ s → 3 ≤ G.degree x) (a : V) (adj : G.Adj r a) :
    G.degree a ≤ 3 := by
  classical
  by_contra! high
  have order := high.trans (G.degree_lt_card_verts a)
  let C : Set V := {x | x ≠ r}
  have sz : Fintype.card C = Fintype.card V - 1 := card_without r
  let E := insert s ((G.neighborFinset r).erase a)
  apply c.proper C (by omega) (by omega) E
  · have bound := Finset.card_insert_le s ((G.neighborFinset r).erase a)
    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr adj),card_neighborFinset_eq_degree,dr] at bound
    exact bound
  · intro x outside
    by_cases isHigh : x.val = a
    · have bound := loss G C x {r} (fun w _ hw => by
        have e : w = r := by_contra fun h => hw (show w ∈ C from h)
        simp [e])
      rw [isHigh,card_singleton] at bound
      exact (Nat.lt_succ_iff.mp (high.trans_le bound)).trans
        (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _)).le
    · have ns : x.val ≠ s := fun h => outside (mem_insert.mpr (.inl h))
      have kept : G.neighborSet x.val ⊆ C := by
        intro w hw e
        have edge : G.Adj x.val r := e ▸ hw
        exact outside (mem_insert.mpr (.inr (mem_erase.mpr
          ⟨isHigh,(G.mem_neighborFinset ..).mpr edge.symm⟩)))
      rw [degree_induce_of_neighborSet_subset kept]
      exact normal x.val x.prop ns

private theorem critical_separate {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Finset V} (c : Critical G D) (r s : V) (ne : r ≠ s)
    (dr : G.degree r = 2) (ds : G.degree s = 2)
    (normal : ∀ x, x ≠ r → x ≠ s → 3 ≤ G.degree x) : ¬G.Adj r s := by
  classical
  intro adj
  let alive := ({r,s} : Finset V)ᶜ
  have count : alive.card = Fintype.card V - 2 := by change (({r,s} : Finset V)ᶜ).card = _; rw [card_compl,card_pair ne]
  have differs (v : V) (h : v ∈ alive) : v ≠ r ∧ v ≠ s := by simpa [alive] using h
  have large : 5 ≤ Fintype.card V := by
    by_contra! small
    obtain ⟨z,_,absent⟩ := exists_mem_notMem_of_card_lt_card
      (show D.card < (univ : Finset V).card by rw [card_univ]; have := c.large; have := c.cap; omega)
    have size := (c.normal z absent).trans_lt (G.degree_lt_card_verts z)
    have all : alive ⊆ G.neighborFinset r := by
      intro x hx
      obtain ⟨xr,xs⟩ := differs x hx
      have saturated := G.degree_lt_card_verts x
      have lower := normal x xr xs
      exact (G.mem_neighborFinset ..).mpr (((G.degree_eq_card_sub_one x).mp (by omega)) xr).symm
    have many : insert s alive ⊆ G.neighborFinset r :=
      insert_subset (G.mem_neighborFinset .. |>.mpr adj) all
    have impossible := card_le_card many
    have away : s ∉ alive := by simp [alive]
    rw [card_insert_of_notMem away,card_neighborFinset_eq_degree,dr,count] at impossible
    omega
  let C : Set V := alive
  have cardC : Fintype.card C = alive.card := Fintype.card_coe _
  let E := (G.neighborFinset r).erase s ∪ (G.neighborFinset s).erase r
  apply c.proper C (by omega) (by omega) E
  · have bound := card_union_le ((G.neighborFinset r).erase s) ((G.neighborFinset s).erase r)
    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr adj),
      card_erase_of_mem ((G.mem_neighborFinset ..).mpr adj.symm),
      card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,dr,ds] at bound
    exact bound
  · intro x no
    obtain ⟨xr,xs⟩ := differs x.val x.prop
    have kept : G.neighborSet x.val ⊆ C := by
      intro w hw
      have wr : w ≠ r := fun e => no (mem_union_left _ (mem_erase.mpr
        ⟨xs,(G.mem_neighborFinset ..).mpr (show G.Adj x.val r from e ▸ hw).symm⟩))
      have ws : w ≠ s := fun e => no (mem_union_right _ (mem_erase.mpr
        ⟨xr,(G.mem_neighborFinset ..).mpr (show G.Adj x.val s from e ▸ hw).symm⟩))
      change w ∈ alive
      simp [alive,wr,ws]
    have same := degree_induce_of_neighborSet_subset kept
    exact (normal _ xr xs).trans (same.symm.trans
      (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _))).le

theorem minimal_model (one : FiniteClaim 21) (bad : ¬TwoDefectClaim.{u}) : HasModel.{u} := by
  classical
  obtain ⟨V,fin,G,dec,D,c⟩ := critical_of_bad bad
  have base := min_two c
  have inhabited : Nonempty V := Fintype.card_pos_iff.mp (by have := c.large; omega)
  obtain ⟨r,dr⟩ : ∃ r, G.degree r = 2 := by
    by_contra! high
    let r := Classical.choice inhabited
    exact c.safe (of_finiteClaim (G := G) one r c.small (base r)
      (fun v _ => by have := high v; have := base v; omega))
  obtain ⟨s,ne,ds⟩ : ∃ s, r ≠ s ∧ G.degree s = 2 := by
    by_contra! high
    exact c.safe (of_finiteClaim (G := G) one r c.small (base r)
      (fun v hv => by have := high v (Ne.symm hv); have := base v; omega))
  have mem (v : V) (eq : G.degree v = 2) : v ∈ D := by
    by_contra no
    have := c.normal v no
    omega
  have usual (x : V) (hr : x ≠ r) (hs : x ≠ s) : 3 ≤ G.degree x := by
    by_contra! low
    have hx := mem x (by have := base x; omega)
    have sub : ({x,r,s} : Finset V) ⊆ D := by
      simp [Finset.insert_subset_iff,hx,mem r dr,mem s ds]
    have excess := Finset.card_le_card sub
    simp [hr,hs,ne] at excess
    have := c.cap
    omega
  exact ⟨V,fin,G,dec,G.dist r s,⟨⟨r,s,ne,c.small,dr,ds,usual,rfl,
    critical_separate c r s ne dr ds usual,
    fun x h => h.elim (critical_near c r s dr usual x)
      (critical_near c s r ds (fun v vs vr => usual v vr vs) x),
    c.high,c.safe⟩⟩⟩

end Erdos64TwoDefectChecker
