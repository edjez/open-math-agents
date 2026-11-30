import Erdos64MarkedProjection

/-!
# Pair selection with arbitrary marked suppliers

Use two copies of the incidence relation. Each deficient supplier has one
shared artificial neighbor across its two copies. That neighbor is subject
to the polynomial constraint, so its selected degree, at most two, vanishes.
-/

namespace Erdos64MixedMarks
open Finset SimpleGraph
open scoped Classical
universe u

/-- A supplier with two neighbors costs one binary variable; an ordinary supplier costs zero
from the full variable budget of twice the number of suppliers. -/
theorem select_weighted_pairs {L R : Type u} [Fintype L] [Fintype R]
    (N : R → Finset L) (D : Finset R) (a : L)
    (two : ∀ r, 2 ≤ (N r).card) (ordinary : ∀ r ∉ D, 3 ≤ (N r).card)
    (budget : 2 * Fintype.card L + D.card < 2 * Fintype.card R + 2) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ N r) ∧ (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  let A := (Bool × L) ⊕ ↥D
  let : DecidableEq A := Classical.decEq _
  let tag (b : Bool) : L ↪ A := ⟨fun l => Sum.inl (b,l), fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2⟩
  let pad (q : Bool × R) : Finset A := if h : q.2 ∈ D then insert (Sum.inr ⟨q.2,h⟩) ((N q.2).map (tag q.1))
    else (N q.2).map (tag q.1)
  have disjoint (d : D) (q : Bool × R) : Sum.inr d ∉ (N q.2).map (tag q.1) := by simp [tag]
  have cap (q : Bool × R) : 3 ≤ (pad q).card := by
    by_cases h : q.2 ∈ D
    · simp only [pad, dif_pos h, card_insert_of_notMem (disjoint _ _), card_map]
      exact Nat.succ_le_succ (two _)
    · simpa [pad,h] using ordinary _ h
  have choices (q : Bool × R) : ∃ e : Fin 3 ↪ A, ∀ i, e i ∈ pad q := by
    obtain ⟨U, inU, size⟩ := exists_subset_card_eq (cap q)
    let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe U).trans size)).symm
    exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun i => inU (e i).prop⟩
  choose triple allowed using choices
  let T := ((univ : Finset A).erase (tag false a)).erase (tag true a)
  have diff : tag true a ≠ tag false a := fun h => Bool.noConfusion (Prod.mk.inj (Sum.inl.inj h)).1
  have enough : T.card < Fintype.card (Bool × R) := by
    have h := Fintype.card_pos_iff.mpr (show Nonempty L from ⟨a⟩)
    change (((univ : Finset A).erase (tag false a)).erase (tag true a)).card < _
    rw [card_erase_of_mem (mem_erase.mpr ⟨diff,mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ]
    change Fintype.card ((Bool × L) ⊕ ↥D) - 1 - 1 < _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
    omega
  obtain ⟨P, used, sub, shape, degrees⟩ := Erdos64Polynomial.exists_even_pairs_on triple T enough
  have inside {q : Bool × R} {y : A} (h : y ∈ P q) : y ∈ pad q := by
    obtain ⟨i, _, e⟩ := mem_image.mp (sub q h)
    exact e ▸ allowed q i
  have only {q : Bool × R} (d : D) (h : Sum.inr d ∈ P q) : q.2 = d.val := by
    have hx := inside h
    by_cases hd : q.2 ∈ D
    · rw [show pad q = insert (Sum.inr ⟨q.2,hd⟩) ((N _).map (tag _)) from dif_pos hd] at hx
      exact (congrArg Subtype.val (Sum.inr.inj ((mem_insert.mp hx).resolve_right (disjoint _ _)))).symm
    · rw [show pad q = (N _).map (tag _) from dif_neg hd] at hx
      exact (disjoint _ _ hx).elim
  have noDummy (q : Bool × R) (d : D) : Sum.inr d ∉ P q := by
    intro h
    have hz : Sum.inr d ∈ T := by simp [T,tag]
    have flag := degrees (Sum.inr d) hz
    dsimp only at flag
    have upper : (univ.filter (fun q => Sum.inr d ∈ P q)).card ≤ (univ : Finset Bool).card := by
      apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
      intro p hp q hq eq
      exact Prod.ext eq ((only _ (mem_filter.mp hp).2).trans (only _ (mem_filter.mp hq).2).symm)
    have positive := card_pos.mpr (show (univ.filter (fun q => Sum.inr d ∈ P q)).Nonempty from
      ⟨q, mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    simp only [card_univ, Fintype.card_bool] at upper
    omega
  have real {q : Bool × R} {y : A} (h : y ∈ P q) : y ∈ (N q.2).map (tag q.1) := by
    have hx := inside h
    by_cases hd : q.2 ∈ D
    · rw [show pad q = insert (Sum.inr ⟨q.2,hd⟩) ((N _).map (tag _)) from dif_pos hd] at hx
      exact (mem_insert.mp hx).resolve_left (fun e => noDummy q _ (e ▸ h))
    · simpa [pad,hd] using hx
  obtain ⟨⟨b, r₀⟩, used₀⟩ := used
  let pairs (r : R) := (N r).filter (fun l => tag b l ∈ P (b,r))
  have sz (r : R) : (pairs r).card = (P (b,r)).card := by
    apply Finset.card_bij (fun l _ => tag b l)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ e => (tag b).injective e
    · intro y hy
      obtain ⟨l, hl, e⟩ := mem_map.mp (real hy)
      exact ⟨l, mem_filter.mpr ⟨hl,e ▸ hy⟩,e⟩
  refine ⟨pairs, ⟨r₀,card_pos.mp ((sz r₀).symm ▸ card_pos.mpr used₀)⟩,
    (fun r => filter_subset _ _), ?_, ?_⟩
  · intro r hr
    rw [sz]
    exact shape _ (card_pos.mp (sz r ▸ card_pos.mpr hr))
  · intro l ne
    have keep : tag b l ∈ T := mem_erase.mpr
      ⟨fun h => ne (Prod.mk.inj (Sum.inl.inj h)).2,
       mem_erase.mpr ⟨fun h => ne (Prod.mk.inj (Sum.inl.inj h)).2, mem_univ _⟩⟩
    have count : (univ.filter (fun r => l ∈ pairs r)).card = (univ.filter (fun q => tag b l ∈ P q)).card := by
      refine Finset.card_bij (fun r _ => (b,r)) ?_ (fun _ _ _ _ e => (Prod.mk.inj e).2) ?_
      · exact fun r hr => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hr).2).2⟩
      · rintro ⟨b',r⟩ h
        have hp := (mem_filter.mp h).2
        obtain ⟨l',hl',eq⟩ := mem_map.mp (real hp)
        have e' : (b',l') = (b,l) := Sum.inl.inj eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
        exact ⟨r,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hl',hp⟩⟩,rfl⟩
    rw [count]
    exact degrees _ keep

/-- Two degree-two vertices in opposite color classes also admit the order-21 projection. -/
theorem opposite_marks_projection_64 {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (small : Fintype.card V ≤ 64)
    (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (different : C s ≠ C t) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
      Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let V₀ (b : Bool) := {v : V // C v ≠ b}
  let V₁ (b : Bool) := {v : V // C v = b}
  have go (b : Bool) (balance : Fintype.card (V₀ b) ≤ Fintype.card (V₁ b))
      :
      ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
        Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
        ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
    let N (r : V₁ b) : Finset (V₀ b) := univ.filter (fun l => G.Adj l.val r.val)
    let D : Finset (V₁ b) := univ.filter (fun r => r.val = s ∨ r.val = t)
    have deg (r : V₁ b) : (N r).card = G.degree r.val := by
      rw [← G.card_neighborFinset_eq_degree]
      refine card_bij (fun l _ => l.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
      · exact fun l h => (G.mem_neighborFinset ..).mpr (mem_filter.mp h).2.symm
      · intro v hv
        have edge := (G.mem_neighborFinset ..).mp hv
        have other : C v ≠ b := fun e => C.valid edge (r.prop.trans e.symm)
        exact ⟨⟨v, other⟩, mem_filter.mpr ⟨mem_univ _, edge.symm⟩, rfl⟩
    have all2 (r : V₁ b) : 2 ≤ (N r).card := by
      rw [deg]
      by_cases hs : r.val = s
      · exact hs ▸ ds
      by_cases ht : r.val = t
      · exact ht ▸ dt
      exact (by decide : 2 ≤ 3).trans (ordinary _ hs ht)
    have regular (r : V₁ b) (outside : r ∉ D) : 3 ≤ (N r).card := by
      rw [deg]
      apply ordinary <;> intro e <;> exact outside (by simp [D,e])
    have one : D.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro r hr q hq
      rcases (mem_filter.mp hr).2 with hs | ht <;> rcases (mem_filter.mp hq).2 with hs' | ht'
      · exact Subtype.ext (hs.trans hs'.symm)
      · exact (different ((congrArg C hs).symm.trans (r.prop.trans (q.prop.symm.trans (congrArg C ht'))))).elim
      · exact (different ((congrArg C hs').symm.trans (q.prop.trans (r.prop.symm.trans (congrArg C ht))))).elim
      · exact Subtype.ext (ht.trans ht'.symm)
    have sides : Fintype.card (V₁ b) + Fintype.card (V₀ b) = Fintype.card V :=
      (Fintype.card_sum ..).symm.trans (Fintype.card_congr (Equiv.sumCompl (fun v => C v = b)))
    obtain ⟨a⟩ : Nonempty (V₀ b) := by
      by_cases hs : C s = b
      · obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (G.neighborFinset s).card by
          rw [card_neighborFinset_eq_degree]; omega)
        have edge := (G.mem_neighborFinset ..).mp hv
        exact ⟨⟨v, fun e => C.valid edge (hs.trans e.symm)⟩⟩
      · exact ⟨⟨s, hs⟩⟩
    obtain ⟨U, _, amount⟩ := exists_subset_card_eq (s := (univ : Finset (V₁ b)))
      (n := Fintype.card (V₀ b)) (by simpa using balance)
    have hU := (Fintype.card_coe U).trans amount
    let D' : Finset U := univ.filter (fun r => r.val ∈ D)
    have count : D'.card ≤ D.card := by
      apply card_le_card_of_injOn (fun r : U => r.val)
      · exact fun r h => (mem_filter.mp h).2
      · exact fun _ _ _ _ eq => Subtype.ext eq
    obtain ⟨P, ne, sub, shape, degrees⟩ := select_weighted_pairs (fun r : U => N r.val) D' a
      (fun r => all2 r.val) (fun r h => regular r.val (fun hd => h (mem_filter.mpr ⟨mem_univ _,hd⟩)))
      (by omega)
    let front : V₀ b ↪ V := Function.Embedding.subtype _
    let back : U ↪ V := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
    have apart (l : V₀ b) (r : U) : front l ≠ back r :=
      fun h => l.prop ((congrArg C h).trans r.val.prop)
    exact Erdos64MarkedProjection.project_to_21 G front back apart (by omega) a P ne
      (fun r l h => (mem_filter.mp (sub r h)).2) shape degrees no4
  let b := C s
  by_cases lt : Fintype.card (V₀ b) < Fintype.card (V₁ b)
  · exact go b lt.le
  · have h0 : Fintype.card (V₀ (!b)) = Fintype.card (V₁ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    have h1 : Fintype.card (V₁ (!b)) = Fintype.card (V₀ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    exact go (!b) (by omega)

/-- The locations of the two marked vertices may be arbitrary. -/
theorem marked_projection_64_any_colors {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (small : Fintype.card V ≤ 64)
    (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
      Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  by_cases same : C s = C t
  · exact Erdos64MarkedProjection.marked_projection_64 G s t C small ds dt ordinary same no4
  · exact opposite_marks_projection_64 G s t C small ds dt ordinary same no4

/-- The finite order-21 assertion yields a 32-cycle for either placement of the marks. -/
theorem cycle32_of_near21_any_colors {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (small : Fintype.card V ≤ 64)
    (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (no4 : ¬cycleGraph 4 ⊑ G)
    (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (near21 : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W ≤ 21 → 2 ≤ H.degree z → (∀ w ≠ z, 3 ≤ H.degree w) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) : cycleGraph 32 ⊑ G := by
  classical
  obtain ⟨W, fin, H, z, size, lower, away, lift⟩ :=
    marked_projection_64_any_colors G s t C small ds dt ordinary no4
  obtain ⟨k, hk, hc⟩ := near21 W H z size lower away
  have bound : 2^k ≤ 21 := by
    obtain ⟨f⟩ := hc
    have h := Fintype.card_le_of_injective f f.injective
    simpa only [Fintype.card_fin] using h.trans size
  have up : k ≤ 4 := by
    by_contra! more
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) more
    change 32 ≤ 2^k at h
    omega
  interval_cases k
  · exact (no8 (lift _ (by decide) hc)).elim
  · exact (no16 (lift _ (by decide) hc)).elim
  · exact lift _ (by decide) hc

end Erdos64MixedMarks
