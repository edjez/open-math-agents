import Erdos64TwoCore

/-! Turning an order bound with degree exceptions into a lower bound on
each side of a vertex separation in any graph without a forbidden cycle. -/
namespace Erdos64SeparatorOrders
open SimpleGraph Finset
open scoped Classical

universe u

def Checked (P : ∀ {W : Type u}, SimpleGraph W → Prop) (L t : ℕ) : Prop :=
  ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (M : Finset W),
    3 ≤ Fintype.card W → Fintype.card W ≤ L → M.card ≤ t →
    (∀ w, 2 ≤ H.degree w) → (∀ w ∉ M, 3 ≤ H.degree w) → P H

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A side closed to outside neighbors except at t boundary vertices has
more than L vertices after adjoining that boundary. -/
theorem side_order (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (lift : ∀ {W X : Type u} {H : SimpleGraph W} {K : SimpleGraph X}, H ⊑ K → P H → P K)
    (bad : ¬P G) (minimum : ∀ v, 3 ≤ G.degree v) {L t : ℕ}
    (small : t ≤ 2) (checked : Checked P L t) (A S : Finset V) (ne : A.Nonempty) (s : S.card ≤ t)
    (closed : ∀ a ∈ A, G.neighborSet a ⊆ ((A ∪ S : Finset V) : Set V)) :
    L < (A ∪ S).card := by
  classical
  let C := A ∪ S
  let K := G.induce (C : Set V)
  let D : Finset (C : Set V) := univ.filter (fun w => w.val ∈ S)
  have size : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have same (x : (C : Set V)) (hx : x.val ∈ A) : K.degree x = G.degree x.val := by
    have h := degree_induce_of_neighborSet_subset (G := G) (s := (C : Set V)) (v := x) (closed _ hx)
    exact (congrArg (@SimpleGraph.degree _ K x) (Subsingleton.elim _ _)).trans h
  obtain ⟨a,ha⟩ := ne
  let x : (C : Set V) := ⟨a,mem_union_left _ ha⟩
  have d := K.degree_lt_card_verts x
  rw [same x ha] at d
  change G.degree a < _ at d
  have deg := minimum a
  have bound : D.card ≤ t := by
    apply le_trans _ s
    apply card_le_card_of_injOn Subtype.val (fun y hy => (mem_filter.mp hy).2)
    exact fun _ _ _ _ eq => Subtype.ext eq
  have normal (y : (C : Set V)) (outside : y ∉ D) : 3 ≤ K.degree y := by
    have ns : y.val ∉ S := fun m => outside (mem_filter.mpr ⟨mem_univ _,m⟩)
    rw [same y ((mem_union.mp y.prop).resolve_right ns)]
    exact minimum _
  by_contra! tooSmall
  obtain ⟨W,fw,H,dh,M,large,cap,low,away,sub⟩ :=
    Erdos64TwoCore.prune_exempt t small _ K D rfl (by omega) bound normal
  obtain ⟨f⟩ := sub
  have hcard := Fintype.card_le_of_injective f f.injective
  change C.card ≤ L at tooSmall
  have claim := checked W H M large (by omega) cap low away
  exact bad (lift ((show H ⊑ K from ⟨f⟩).trans (Embedding.induce _).isContained) claim)

/-- Two nonempty separated sides force total order plus boundary size at least 2L+2. -/
theorem cut_order (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (lift : ∀ {W X : Type u} {H : SimpleGraph W} {K : SimpleGraph X}, H ⊑ K → P H → P K)
    (bad : ¬P G) (minimum : ∀ v, 3 ≤ G.degree v) {L t : ℕ}
    (small : t ≤ 2) (checked : Checked P L t) (A B S : Finset V)
    (na : A.Nonempty) (nb : B.Nonempty) (ab : Disjoint A B) (s : S.card ≤ t)
    (ca : ∀ a ∈ A, G.neighborSet a ⊆ ((A ∪ S : Finset V) : Set V))
    (cb : ∀ b ∈ B, G.neighborSet b ⊆ ((B ∪ S : Finset V) : Set V)) :
    2*L+2 ≤ Fintype.card V + S.card := by
  classical
  have left := side_order G P lift bad minimum small checked A S na s ca
  have right := side_order G P lift bad minimum small checked B S nb s cb
  have shared : (A ∪ S) ∩ (B ∪ S) ⊆ S := by
    intro x hx
    rcases mem_inter.mp hx with ⟨ha,hb⟩
    rcases mem_union.mp ha with a|m
    · exact (mem_union.mp hb).resolve_left (fun b => Finset.disjoint_left.mp ab a b)
    · exact m
  have both := card_union_add_card_inter (A ∪ S) (B ∪ S)
  have big := card_le_univ ((A ∪ S) ∪ (B ∪ S))
  have sep := card_le_card shared
  omega

/-- A finite one-mark result allows any exceptional set of cardinality at most one. -/
theorem checked_one (P : ∀ {W : Type u}, SimpleGraph W → Prop) (L : ℕ)
    (one : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (w : W),
      Fintype.card W ≤ L → 2 ≤ H.degree w → (∀ v ≠ w, 3 ≤ H.degree v) → P H) : Checked P L 1 := by
  classical
  intro W _ H _ M large upper cap low away
  obtain ⟨w⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  by_cases occupied : M.Nonempty
  · obtain ⟨v,hv⟩ := occupied
    exact one W H v upper (low _) (fun x hn => away x (fun mem => hn (card_le_one.mp cap x mem v hv)))
  · exact one W H w upper (low _) (fun x _ => away x (fun mem => occupied ⟨x,mem⟩))

/-- A side with at most t vertices incident to crossing edges has order above L.
The exceptional vertices may lose several neighbors at once. -/
theorem edge_side_order (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (lift : ∀ {W X : Type u} {H : SimpleGraph W} {K : SimpleGraph X}, H ⊑ K → P H → P K)
    (bad : ¬P G) (minimum : ∀ v, 3 ≤ G.degree v) {L t : ℕ}
    (small : t ≤ 2) (checked : Checked P L t) (A D : Finset V)
    (large : t < A.card) (few : D.card ≤ t)
    (closed : ∀ x ∈ A, x ∉ D → G.neighborSet x ⊆ (A : Set V)) : L < A.card := by
  classical
  let C := A \ D
  let S := A ∩ D
  have eq : C ∪ S = A := by
    ext x
    simp only [C,S,mem_union,mem_sdiff,mem_inter]
    tauto
  have ne : C.Nonempty := by
    obtain ⟨x,ha,hd⟩ := exists_mem_notMem_of_card_lt_card (show D.card < A.card by omega)
    exact ⟨x,mem_sdiff.mpr ⟨ha,hd⟩⟩
  have bound := side_order G P lift bad minimum small checked C S ne
    ((card_le_card inter_subset_right).trans few) (by
      intro x hx
      rw [eq]
      have h := mem_sdiff.mp hx
      exact closed x h.1 h.2)
  simpa only [eq] using bound

/-- The two sides of an edge cut may use different finite defect budgets. -/
theorem edge_cut_order (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (lift : ∀ {W X : Type u} {H : SimpleGraph W} {K : SimpleGraph X}, H ⊑ K → P H → P K)
    (bad : ¬P G) (minimum : ∀ v, 3 ≤ G.degree v) {L R t u' : ℕ}
    (ts : t ≤ 2) (us : u' ≤ 2) (left : Checked P L t) (right : Checked P R u')
    (A B D E : Finset V) (ab : Disjoint A B)
    (na : t < A.card) (nb : u' < B.card) (d : D.card ≤ t) (e : E.card ≤ u')
    (ca : ∀ x ∈ A, x ∉ D → G.neighborSet x ⊆ (A : Set V))
    (cb : ∀ x ∈ B, x ∉ E → G.neighborSet x ⊆ (B : Set V)) :
    L+R+2 ≤ Fintype.card V := by
  have la := edge_side_order G P lift bad minimum ts left A D na d ca
  have lb := edge_side_order G P lift bad minimum us right B E nb e cb
  have total := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint ab] at total
  omega

end Erdos64SeparatorOrders
