import Erdos64TwoCore

/-! A vertex separator of size at most two in a minimal two-defect graph
separates the marked vertices. Adding their common edge removes every such cut. -/

namespace Erdos64MarkedSeparators

open SimpleGraph Finset
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- No proper induced graph on at least three vertices meets the degree floor
away from an exceptional set of the specified size. -/
def Minimal (t : ℕ) : Prop :=
  ∀ (C E : Finset V), 3 ≤ C.card → C.card < Fintype.card V → E.card ≤ t →
    (∀ w : (C : Set V), w.val ∉ E → 3 ≤ (G.induce (C : Set V)).degree w) → False

/-- In a smallest counterexample, the exceptional vertices of a proper
induced subgraph may have arbitrary degree before pruning. The target property
may be any property that passes from a contained graph to its host. -/
theorem minimal_of_smaller
    (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (lift : ∀ {W X : Type u} {H : SimpleGraph W} {K : SimpleGraph X}, H ⊑ K → P H → P K)
    (bad : ¬P G)
    (smaller : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (D : Finset W), 3 ≤ Fintype.card W → Fintype.card W < Fintype.card V → D.card ≤ 2 →
      (∀ w, 2 ≤ H.degree w) → (∀ w ∉ D, 3 ≤ H.degree w) → P H) : Minimal G 2 := by
  classical
  intro C E large proper cap ordinary
  let X := (C : Set V)
  let K := G.induce X
  let M : Finset X := univ.filter (fun x => x.val ∈ E)
  have marks : M.card ≤ 2 := by
    apply le_trans _ cap
    apply card_le_card_of_injOn (fun x : X => x.val)
    · exact fun x hx => (mem_filter.mp hx).2
    · exact fun _ _ _ _ eq => Subtype.ext eq
  have normal (x : X) (hx : x ∉ M) : 3 ≤ K.degree x :=
    ordinary x (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
  have size : Fintype.card X = C.card := Fintype.card_coe C
  obtain ⟨W,fw,H,dh,D,large',_,few,low,away,sub⟩ :=
    Erdos64TwoCore.two_core_edge_bound K M (size.symm ▸ large) marks normal K.edgeFinset.card le_rfl
  obtain ⟨f⟩ := sub
  have limit : Fintype.card W ≤ Fintype.card X := Fintype.card_le_of_injective f f.injective
  have result := smaller W H D large' (by omega) few low away
  exact bad (lift ((show H ⊑ K from ⟨f⟩).trans (SimpleGraph.Embedding.induce X).isContained) result)

/-- All neighbors of vertices on one side stay in that side or its separator.
Each such side requires more than t vertices in its separator and marked interior combined. -/
theorem separator_budget {t : ℕ} (critical : Minimal G t) (D : Finset V)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ D, 3 ≤ G.degree v)
    (A S : Finset V) (nonempty : A.Nonempty)
    (proper : (A ∪ S).card < Fintype.card V)
    (closed : ∀ a ∈ A, G.neighborSet a ⊆ ((A ∪ S : Finset V) : Set V)) :
    t < S.card + (D ∩ A).card := by
  classical
  let C := A ∪ S
  have same (x : (C : Set V)) (hx : x.val ∈ A) :
      (G.induce (C : Set V)).degree x = G.degree x.val := by
    have h := degree_induce_of_neighborSet_subset (G := G) (s := (C : Set V)) (v := x) (closed _ hx)
    exact (congrArg (@SimpleGraph.degree _ (G.induce (C : Set V)) x) (Subsingleton.elim _ _)).trans h
  obtain ⟨a,ha⟩ := nonempty
  let x : (C : Set V) := ⟨a, mem_union_left _ ha⟩
  have large : 3 ≤ C.card := by
    have lt := (G.induce (C : Set V)).degree_lt_card_verts x
    rw [same x ha] at lt
    have card : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
    have := floor a
    change G.degree a < _ at lt
    omega
  by_contra! small
  apply critical C (S ∪ (D ∩ A)) large proper ((card_union_le ..).trans small)
  intro y outside
  have ns : y.val ∉ S := fun hy => outside (mem_union_left _ hy)
  have interior : y.val ∈ A := (mem_union.mp y.prop).resolve_right ns
  have normal : y.val ∉ D := fun hy => outside (mem_union_right _ (mem_inter.mpr ⟨hy,interior⟩))
  rw [same y interior]
  exact ordinary _ normal

/-- A nontrivial separation of a minimal two-defect graph by at most two
vertices has exactly two boundary vertices and puts one mark on each side. -/
theorem pair_separates_marks (critical : Minimal G 2) {r s : V}
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ r → v ≠ s → 3 ≤ G.degree v)
    (A B S : Finset V) (na : A.Nonempty) (nb : B.Nonempty) (apart : Disjoint A B)
    (pa : (A ∪ S).card < Fintype.card V) (pb : (B ∪ S).card < Fintype.card V)
    (ca : ∀ a ∈ A, G.neighborSet a ⊆ ((A ∪ S : Finset V) : Set V))
    (cb : ∀ b ∈ B, G.neighborSet b ⊆ ((B ∪ S : Finset V) : Set V))
    (small : S.card ≤ 2) :
    S.card = 2 ∧ ((r ∈ A ∧ s ∈ B) ∨ (s ∈ A ∧ r ∈ B)) := by
  classical
  let D : Finset V := {r,s}
  have normal (v : V) (h : v ∉ D) : 3 ≤ G.degree v := by
    exact ordinary v (fun eq => h (by simp [D,eq])) (fun eq => h (by simp [D,eq]))
  have left := separator_budget G critical D floor normal A S na pa ca
  have right := separator_budget G critical D floor normal B S nb pb cb
  have dis : Disjoint (D ∩ A) (D ∩ B) := apart.mono inter_subset_right inter_subset_right
  have sub : (D ∩ A) ∪ (D ∩ B) ⊆ D := union_subset inter_subset_left inter_subset_left
  have total := card_le_card sub
  rw [card_union_of_disjoint dis] at total
  have cap : D.card ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (D ∩ A).card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (D ∩ B).card by omega)
  obtain ⟨xd, xa⟩ := mem_inter.mp hx
  obtain ⟨yd, yb⟩ := mem_inter.mp hy
  have different : x ≠ y := fun eq => Finset.disjoint_left.mp apart xa (eq ▸ yb)
  refine ⟨by omega,?_⟩
  have xx : x = r ∨ x = s := by simpa [D] using xd
  have yy : y = r ∨ y = s := by simpa [D] using yd
  rcases xx with xr | xs <;> rcases yy with yr | ys
  · exact (different (xr.trans yr.symm)).elim
  · exact Or.inl ⟨xr ▸ xa,ys ▸ yb⟩
  · exact Or.inr ⟨xs ▸ xa,yr ▸ yb⟩
  · exact (different (xs.trans ys.symm)).elim

/-- Every partition of the surviving vertices after deleting at most two
vertices has an edge across it in the graph obtained by joining the marks. -/
theorem joined_marks_cross (critical : Minimal G 2) {r s : V}
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ r → v ≠ s → 3 ≤ G.degree v)
    (A B S : Finset V) (na : A.Nonempty) (nb : B.Nonempty)
    (apart : Disjoint A B) (sa : Disjoint A S) (sb : Disjoint B S)
    (cover : ∀ v, v ∈ A ∨ v ∈ B ∨ v ∈ S) (small : S.card ≤ 2) :
    ∃ a ∈ A, ∃ b ∈ B, (G ⊔ edge r s).Adj a b := by
  classical
  by_contra! separated
  have proper (X Y : Finset V) (ne : Y.Nonempty) (dis : Disjoint X Y) (sep : Disjoint Y S) :
      (X ∪ S).card < Fintype.card V := by
    obtain ⟨y,hy⟩ := ne
    rw [← card_univ]
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨subset_univ _,?_⟩
    intro eq
    have mem : y ∈ X ∪ S := eq ▸ mem_univ y
    rcases mem_union.mp mem with h | h
    · exact Finset.disjoint_left.mp dis h hy
    · exact Finset.disjoint_left.mp sep hy h
  have ca (a : V) (ha : a ∈ A) : G.neighborSet a ⊆ ((A ∪ S : Finset V) : Set V) := by
    intro v hv
    rcases cover v with h | h | h
    · exact mem_union_left _ h
    · exact (separated a ha v h (Or.inl hv)).elim
    · exact mem_union_right _ h
  have cb (b : V) (hb : b ∈ B) : G.neighborSet b ⊆ ((B ∪ S : Finset V) : Set V) := by
    intro v hv
    rcases cover v with h | h | h
    · exact (separated v h b hb (Or.inl (show G.Adj b v from hv).symm)).elim
    · exact mem_union_left _ h
    · exact mem_union_right _ h
  obtain ⟨_,h | h⟩ := pair_separates_marks G critical floor ordinary A B S na nb apart
    (proper A B nb apart sb) (proper B A na apart.symm sa) ca cb small
  · exact separated r h.1 s h.2 (Or.inr ((edge_adj ..).mpr
      ⟨Or.inl ⟨rfl,rfl⟩,fun eq => Finset.disjoint_left.mp apart h.1 (eq ▸ h.2)⟩))
  · exact separated s h.1 r h.2 (Or.inr ((edge_adj ..).mpr
      ⟨Or.inr ⟨rfl,rfl⟩,fun eq => Finset.disjoint_left.mp apart h.1 (eq ▸ h.2)⟩))

/-- Joining the marks leaves a connected graph after deleting any two or fewer vertices. -/
theorem joined_marks_connected (critical : Minimal G 2) {r s : V}
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ r → v ≠ s → 3 ≤ G.degree v)
    (large : 3 ≤ Fintype.card V) (S : Finset V) (small : S.card ≤ 2) :
    ((G ⊔ edge r s).induce {v | v ∉ S}).Connected := by
  classical
  let H := (G ⊔ edge r s).induce {v | v ∉ S}
  have exists_out : ∃ v : V, v ∉ S := by
    by_contra! all
    have eq := eq_univ_of_forall all
    have sz := congrArg Finset.card eq
    rw [card_univ] at sz
    omega
  obtain ⟨v,hv⟩ := exists_out
  let start : {v : V // v ∉ S} := ⟨v,hv⟩
  apply (connected_iff_exists_forall_reachable (G := H)).mpr
  refine ⟨start,?_⟩
  intro finish
  by_contra far
  let reached (w : V) := ∃ h : w ∉ S, H.Reachable start ⟨w,h⟩
  let A := univ.filter reached
  let B := univ.filter (fun w => w ∉ S ∧ ¬reached w)
  have ma (w : V) : w ∈ A ↔ reached w := by simp [A]
  have mb (w : V) : w ∈ B ↔ w ∉ S ∧ ¬reached w := by simp [B]
  have cover (w : V) : w ∈ A ∨ w ∈ B ∨ w ∈ S := by
    by_cases ws : w ∈ S
    · exact Or.inr (Or.inr ws)
    by_cases ra : reached w
    · exact Or.inl ((ma _).mpr ra)
    · exact Or.inr (Or.inl ((mb _).mpr ⟨ws,ra⟩))
  have na : A.Nonempty := ⟨v,(ma _).mpr ⟨hv,Reachable.refl start⟩⟩
  have nb : B.Nonempty := ⟨finish.val,(mb _).mpr ⟨finish.prop,fun ⟨_,p⟩ => far p⟩⟩
  have ab : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb => ((mb a).mp hb).2 ((ma a).mp ha)
  have sa : Disjoint A S := Finset.disjoint_left.mpr fun a ha hs => ((ma a).mp ha).choose hs
  have sb : Disjoint B S := Finset.disjoint_left.mpr fun b hb hs => ((mb b).mp hb).1 hs
  obtain ⟨a,ha,b,hb,edge'⟩ := joined_marks_cross G critical floor ordinary A B S na nb ab sa sb cover small
  obtain ⟨haS,path⟩ := (ma a).mp ha
  obtain ⟨hbS,unreached⟩ := (mb b).mp hb
  exact unreached ⟨hbS,path.trans ((show H.Adj ⟨a,haS⟩ ⟨b,hbS⟩ from edge').reachable)⟩

end Erdos64MarkedSeparators
