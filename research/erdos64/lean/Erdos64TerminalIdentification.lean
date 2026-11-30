import Erdos64TerminalSpectrum
import Erdos64Parity

/-! Identifying two distinct marked vertices turns a cycle in the quotient into
an original cycle or a simple terminal path of the same length. -/

namespace Erdos64TerminalIdentification
open SimpleGraph Finset Erdos64TerminalSpectrum
open scoped Classical

universe u
variable {V : Type u}

private theorem extend {G : SimpleGraph V} {s : V} {a x : {v : V // v ≠ s}}
    (p : (G.induce {v | v ≠ s}).Walk a x) (hp : p.IsPath) (h : G.Adj x.val s) :
    PathLength G a.val s (p.length+1) := by
  let f := Embedding.induce (G := G) {v : V | v ≠ s}
  let q := p.map f.toHom
  have away : s ∉ q.support := by
    intro hs
    obtain ⟨y, _, hy⟩ := List.mem_map.mp ((p.support_map f.toHom) ▸ hs)
    exact y.prop hy
  exact ⟨q.concat h,(hp.map f.injective).concat away h,(q.length_concat h).trans (by simp [q])⟩

private theorem close {G : SimpleGraph V} {s : V} {a x : {v : V // v ≠ s}}
    (p : (G.induce {v | v ≠ s}).Walk a x) (hp : p.IsPath)
    (ha : G.Adj s a.val) (hx : G.Adj x.val s) {m : ℕ}
    (size : p.length + 2 = m) (long : 3 ≤ m) : cycleGraph m ⊑ G := by
  let f := Embedding.induce (G := G) {v : V | v ≠ s}
  let q := p.map f.toHom
  have away : s ∉ q.support := by
    intro hs
    obtain ⟨y, _, hy⟩ := List.mem_map.mp ((p.support_map f.toHom) ▸ hs)
    exact y.prop hy
  let c := Walk.cons ha (q.concat hx)
  have lc : c.length = (q.concat hx).length + 1 := rfl
  have lm : q.length = p.length := p.length_map f.toHom
  have len : c.length = m := by
    have := q.length_concat hx
    omega
  apply (cycleGraph_isContained_iff long).mpr
  refine ⟨s,c,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,len ▸ long⟩,len⟩
  have tail := Walk.tail_cons ha (q.concat hx)
  change (Walk.cons ha (q.concat hx)).tail.IsPath
  rw [tail]
  exact (Walk.isPath_copy _ _ _).mpr ((hp.map f.injective).concat away hx)

/-- Delete s and attach its two neighbors at a instead. Every cycle of a
length missing in the original graph certifies a simple a–s path of that length. -/
theorem path_of_identification (G : SimpleGraph V) (s : V) (a u v : {x : V // x ≠ s})
    (au : a ≠ u) (av : a ≠ v) (su : G.Adj s u.val) (sv : G.Adj s v.val)
    {m : ℕ} (long : 3 ≤ m) (absent : ¬cycleGraph m ⊑ G)
    (found : cycleGraph m ⊑ (G.induce {x | x ≠ s} ⊔ edge a u ⊔ edge a v)) :
    PathLength G a.val s m := by
  classical
  let H := G.induce {x : V | x ≠ s}
  have base : ¬cycleGraph m ⊑ H := fun emb => absent (emb.trans (Embedding.induce _).isContained)
  by_cases one : cycleGraph m ⊑ (H ⊔ edge a u)
  · obtain ⟨p,hp,hl⟩ := path_of_added_edge au long base one
    have path := extend p hp su.symm
    exact (show p.length+1 = m by omega) ▸ path
  obtain ⟨p,hp,hl⟩ := path_of_added_edge av long one found
  cases p with
  | nil => exact (av rfl).elim
  | @cons _ x _ first q =>
    obtain ⟨hq,avoid⟩ := (Walk.cons_isPath_iff ..).mp hp
    have old : ∀ e ∈ q.edges, e ∈ H.edgeSet := by
      intro e he
      have mem := q.edges_subset_edgeSet he
      rw [edgeSet_sup,edgeSet_edge_of_ne au] at mem
      rcases mem with hg|hs
      · exact hg
      · have eqn := Set.mem_singleton_iff.mp hs
        exact (avoid (q.fst_mem_support_of_mem_edges (eqn ▸ he))).elim
    let r := q.transfer H old
    have hr : r.IsPath := hq.transfer _
    have len : r.length+2 = m := by
      simp only [Walk.length_cons] at hl
      simp only [r,Walk.length_transfer]
      omega
    rcases first with edgeOld | edgeNew
    · have path : (Walk.cons edgeOld r).IsPath := (Walk.cons_isPath_iff ..).mpr
        ⟨hr,by simpa [r] using avoid⟩
      have result := extend (Walk.cons edgeOld r) path sv.symm
      exact (show (Walk.cons edgeOld r).length+1 = m by simpa using len) ▸ result
    · have xu : x = u := by have := (edge_adj ..).mp edgeNew; grind
      subst x
      exact (absent (close r hr su sv.symm len long)).elim


private theorem drop_counts [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (x : {v : V // v ≠ s}) :
    let H := G.induce {v : V | v ≠ s}
    G.degree x.val ≤ H.degree x + 1 ∧ (¬G.Adj x.val s → G.degree x.val = H.degree x) := by
  classical
  have h := G.map_neighborFinset_induce (s := {v : V | v ≠ s}) x
  have eq : G.neighborFinset x.val ∩ ({v : V | v ≠ s} : Set V).toFinset =
      (G.neighborFinset x.val).erase s := by ext y; simp [and_comm]
  rw [eq] at h
  have cnt := congrArg Finset.card h
  rw [card_map,card_neighborFinset_eq_degree] at cnt
  constructor
  · by_cases hs : s ∈ G.neighborFinset x.val
    · have := card_erase_add_one hs
      rw [card_neighborFinset_eq_degree] at this
      omega
    · rw [erase_eq_of_notMem hs,card_neighborFinset_eq_degree] at cnt
      omega
  · intro miss
    have ns : s ∉ G.neighborFinset x.val := fun hm => miss ((G.mem_neighborFinset ..).mp hm)
    rw [erase_eq_of_notMem ns,card_neighborFinset_eq_degree] at cnt
    exact cnt.symm

private theorem fresh_degree [Fintype V] (H K : SimpleGraph V)
    [DecidableRel H.Adj] [DecidableRel K.Adj] {a b : V}
    (sub : H ≤ K) (old : ¬H.Adj a b) (new : K.Adj a b) : H.degree a + 1 ≤ K.degree a := by
  classical
  have incl : insert b (H.neighborFinset a) ⊆ K.neighborFinset a := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact (K.mem_neighborFinset ..).mpr new
    · exact (K.mem_neighborFinset ..).mpr (sub ((H.mem_neighborFinset ..).mp h))
  have := card_le_card incl
  rwa [card_insert_of_notMem (fun h => old ((H.mem_neighborFinset ..).mp h)),
    card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at this

/-- One shared neighbor may lose a degree. The other neighbor of s is fresh
at a in a square-free graph and restores the degree at both ends. -/
theorem path_length_from_quotient [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r s : V) (rs : r ≠ s) (separate : ¬G.Adj r s)
    (dr : 2 ≤ G.degree r) (ds : G.degree s = 2)
    (ordinary : ∀ x, x ≠ r → x ≠ s → 3 ≤ G.degree x)
    (no4 : ¬cycleGraph 4 ⊑ G) (P : ℕ → Prop) (absent : ∀ m, P m → ¬cycleGraph m ⊑ G)
    (oracle : ∀ (J : SimpleGraph {v : V // v ≠ s}) [DecidableRel J.Adj] (w),
      2 ≤ J.degree w → (∀ x ≠ w, 3 ≤ J.degree x) → ∃ m, 3 ≤ m ∧ P m ∧ cycleGraph m ⊑ J) :
    ∃ m, P m ∧ PathLength G r s m := by
  classical
  obtain ⟨i,j,ij,neighbors⟩ := card_eq_two.mp ((G.card_neighborFinset_eq_degree s).trans ds)
  have mem (w : V) : G.Adj s w ↔ w = i ∨ w = j := by
    rw [← G.mem_neighborFinset,neighbors]; simp
  have si := (mem i).mpr (Or.inl rfl)
  have sj := (mem j).mpr (Or.inr rfl)
  have pick : ∃ u v, u ≠ v ∧ G.Adj s u ∧ G.Adj s v ∧ ¬G.Adj r v ∧
      (∀ w, G.Adj s w → w = u ∨ w = v) := by
    by_cases hj : G.Adj r j
    · have hi : ¬G.Adj r i := fun h =>
        no4 (Erdos64Parity.square_of_four h si.symm sj hj.symm rs ij)
      exact ⟨j,i,ij.symm,sj,si,hi,fun w hw => ((mem w).mp hw).symm⟩
    · exact ⟨i,j,ij,si,sj,hj,fun w hw => (mem w).mp hw⟩
  obtain ⟨u,v,uv,su,sv,rv,cover⟩ := pick
  let Y := {x : V // x ≠ s}
  let a : Y := ⟨r,rs⟩
  let b : Y := ⟨u,su.ne.symm⟩
  let c : Y := ⟨v,sv.ne.symm⟩
  have ab : a ≠ b := fun h => separate ((show r = u from congrArg Subtype.val h) ▸ su.symm)
  have ac : a ≠ c := fun h => separate ((show r = v from congrArg Subtype.val h) ▸ sv.symm)
  let H := G.induce {x : V | x ≠ s}
  let K := H ⊔ edge a b ⊔ edge a c
  have sub : H ≤ K := le_trans le_sup_left le_sup_left
  have added : K.Adj a c := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,ac⟩)
  have bounds (x : Y) := drop_counts G s x
  have base (x : Y) : H.degree x ≤ K.degree x := H.degree_le_of_le sub
  obtain ⟨m,hm,allowed,cyc⟩ := oracle K b (by
    have d := ordinary u (fun e => ab (Subtype.ext e.symm)) b.prop
    have h := (bounds b).1
    change G.degree u ≤ H.degree b + 1 at h
    exact (show 2 ≤ H.degree b by omega).trans (base b)) (by
    intro x xb
    by_cases xa : x = a
    · subst x
      have orig := (bounds a).2 separate
      have more := fresh_degree H K sub (show ¬H.Adj a c from rv) added
      change G.degree r = H.degree a at orig
      omega
    have d := ordinary x.val (fun e => xa (Subtype.ext e)) x.prop
    by_cases xc : x = c
    · subst x
      have down := (bounds c).1
      have up := fresh_degree H K sub (show ¬H.Adj c a from fun e => rv e.symm) added.symm
      change G.degree c.val ≤ H.degree c + 1 at down
      omega
    have ns : ¬G.Adj x.val s := fun e => ((cover _ e.symm).elim
      (fun h => xb (Subtype.ext h)) (fun h => xc (Subtype.ext h)))
    exact d.trans (((bounds x).2 ns).le.trans (base x)))
  exact ⟨m,allowed,path_of_identification G s a b c ab ac su sv hm (absent m allowed) cyc⟩

/-- A one-defect census through L forces a simple terminal path of length
4, 8 or 16 through order L+1, including when the terminals share a neighbor. -/
theorem short_terminal_path [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r s : V) (rs : r ≠ s) (separate : ¬G.Adj r s)
    (dr : 2 ≤ G.degree r) (ds : G.degree s = 2) (ordinary : ∀ x, x ≠ r → x ≠ s → 3 ≤ G.degree x)
    (absent : ¬(cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G))
    (L : ℕ) (size : Fintype.card V ≤ L+1)
    (oracle : ∀ (W : Type u) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj] (w : W),
      Fintype.card W ≤ L → 2 ≤ J.degree w → (∀ x ≠ w, 3 ≤ J.degree x) →
      cycleGraph 4 ⊑ J ∨ cycleGraph 8 ⊑ J ∨ cycleGraph 16 ⊑ J) :
    PathLength G r s 4 ∨ PathLength G r s 8 ∨ PathLength G r s 16 := by
  classical
  let P (m : ℕ) := m = 4 ∨ m = 8 ∨ m = 16
  obtain ⟨m,hm,path⟩ := path_length_from_quotient G r s rs separate dr ds ordinary
    (fun c => absent (Or.inl c)) P (by
      intro m hm h
      rcases hm with rfl|rfl|rfl
      · exact absent (Or.inl h)
      · exact absent (Or.inr (Or.inl h))
      · exact absent (Or.inr (Or.inr h))) (by
      intro J dJ w low regular
      have count : Fintype.card {v : V // v ≠ s} = Fintype.card V - 1 := by
        change Fintype.card {v : V // ¬v = s} = _
        rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
      rcases oracle _ J w (by omega) low regular with c|c|c
      · exact ⟨4,by decide, Or.inl rfl,c⟩
      · exact ⟨8,by decide, Or.inr (Or.inl rfl),c⟩
      · exact ⟨16,by decide, Or.inr (Or.inr rfl),c⟩)
  rcases hm with rfl|rfl|rfl
  · exact Or.inl path
  · exact Or.inr (Or.inl path)
  · exact Or.inr (Or.inr path)

end Erdos64TerminalIdentification
