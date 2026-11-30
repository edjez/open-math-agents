import Erdos64Parity
import Erdos64Polynomial

/-!
# Projecting a bipartite graph with two marked degree defects

Two suppliers of degree two can share one artificial third neighbor. The
polynomial constraint at this neighbor rules out its selection. At most
32 suppliers suffice, so deleting a possible leaf from the contracted
graph leaves at most 21 vertices.
-/

namespace Erdos64MarkedProjection

open Finset SimpleGraph
open scoped Classical
universe u v w

/-- Select pairs from a family of neighborhoods. Two deficient suppliers
may share one artificial third neighbor when there is an extra supplier. -/
theorem select_marked_pairs {L R : Type*} [Fintype L] [Fintype R]
    (N : R → Finset L) (D : Finset R) (a : L)
    (two : ∀ r, 2 ≤ (N r).card) (ordinary : ∀ r ∉ D, 3 ≤ (N r).card)
    (count : D.card ≤ 2)
    (room : Fintype.card L < Fintype.card R ∨ (D = ∅ ∧ Fintype.card L ≤ Fintype.card R)) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ N r) ∧ (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  let : DecidableEq (Option L) := Classical.decEq _
  let padded (r : R) : Finset (Option L) :=
    if r ∈ D then insert none ((N r).map Function.Embedding.some) else (N r).map Function.Embedding.some
  have cap (r : R) : 3 ≤ (padded r).card := by
    by_cases hr : r ∈ D
    · simpa [padded, hr] using Nat.succ_le_succ (two r)
    · simpa [padded, hr] using ordinary r hr
  have choices (r : R) : ∃ e : Fin 3 ↪ Option L, ∀ i, e i ∈ padded r := by
    obtain ⟨T, sub, sz⟩ := exists_subset_card_eq (cap r)
    let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans sz)).symm
    exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun i => sub (e i).prop⟩
  choose tri allowed using choices
  let T := if D = ∅ then ((univ : Finset (Option L)).erase (some a)).erase none
    else (univ : Finset (Option L)).erase (some a)
  have enough : T.card < Fintype.card R := by
    have pos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨a⟩
    by_cases hd : D = ∅
    · have h := room.elim Nat.le_of_lt And.right
      simp [T, hd, card_erase_of_mem, Fintype.card_option]; omega
    · have h := room.resolve_right (fun h => hd h.1)
      simpa [T, hd, card_erase_of_mem] using h
  obtain ⟨P, nonempty, within, shape, degrees⟩ := Erdos64Polynomial.exists_even_pairs_on tri T enough
  have inside {r : R} {z : Option L} (h : z ∈ P r) : z ∈ padded r := by
    obtain ⟨i, _, eq⟩ := mem_image.mp (within r h)
    exact eq ▸ allowed r i
  have none_only {r : R} (h : none ∈ P r) : r ∈ D := by
    by_contra hr
    simpa [padded, hr] using inside h
  have absent (r : R) : none ∉ P r := by
    intro h
    have hr := none_only h
    have nd : D ≠ ∅ := nonempty_iff_ne_empty.mp ⟨r, hr⟩
    have mask : none ∈ T := by simp [T, nd]
    have upper : (univ.filter (fun r => none ∈ P r)).card ≤ 2 :=
      (card_le_card (fun r h => none_only (mem_filter.mp h).2)).trans count
    have positive : 0 < (univ.filter (fun r => none ∈ P r)).card :=
      card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    have flag := degrees none mask
    dsimp only at flag
    omega
  let pairs (r : R) := (P r).eraseNone
  have sz (r : R) : (pairs r).card = (P r).card := card_eraseNone_of_not_mem (absent r)
  refine ⟨pairs, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, h⟩ := nonempty
    exact ⟨r, card_pos.mp ((sz r).symm ▸ card_pos.mpr h)⟩
  · intro r x h
    have hx := inside (mem_eraseNone.mp h)
    by_cases hr : r ∈ D <;> simpa [padded, hr] using hx
  · intro r hr
    rw [sz]
    exact shape r (card_pos.mp (sz r ▸ card_pos.mpr hr))
  · intro l diff
    have hl : some l ∈ T := by by_cases hd : D = ∅ <;> simp [T, hd, diff]
    have eq : (univ.filter (fun r => l ∈ pairs r)) = univ.filter (fun r => some l ∈ P r) := by
      ext r; simp only [pairs, mem_filter, mem_univ, mem_eraseNone, true_and]
    rw [eq]
    exact degrees (some l) hl

private theorem degree_remove_vertex {X : Type u} [Fintype X] (Q : SimpleGraph X)
    [DecidableRel Q.Adj] (a : X) (x : {y : X // y ≠ a}) :
    (Q.induce {y | y ≠ a}).degree x = if Q.Adj x.val a then Q.degree x.val - 1 else Q.degree x.val := by
  classical
  let S : Set X := {y | y ≠ a}
  have h := Q.map_neighborFinset_induce (s := S) x
  have he : Q.neighborFinset x.val ∩ S.toFinset = (Q.neighborFinset x.val).erase a := by
    ext y
    simp [S, and_comm]
  rw [he] at h
  have hc := congrArg Finset.card h
  rw [card_map, card_neighborFinset_eq_degree] at hc
  change (Q.induce S).degree x = _
  rw [hc]
  by_cases ha : Q.Adj x.val a
  · rw [if_pos ha, card_erase_of_mem ((Q.mem_neighborFinset _ _).mpr ha), card_neighborFinset_eq_degree]
  · rw [if_neg ha, erase_eq_of_notMem (by simpa using ha), card_neighborFinset_eq_degree]

/-- Contract at most 32 pairs, retaining a single mark and removing a possible leaf. -/
theorem project_to_21 {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (cap : Fintype.card R ≤ 32)
    (a : L) (pairs : R → Finset L) (somePair : ∃ r, (pairs r).Nonempty)
    (adj : ∀ r l, l ∈ pairs r → G.Adj (front l) (back r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2)
    (leftDegrees : ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
      Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let rel (l : L) (r : R) := G.Adj (front l) (back r)
  let d (l : L) := (univ.filter (fun r => l ∈ pairs r)).card
  let S : Finset L := univ.filter (fun l => 0 < d l)
  have memS {l : L} {r : R} (hl : l ∈ pairs r) : l ∈ S :=
    mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hl⟩⟩⟩
  have included (r : R) : pairs r ⊆ S.filter (fun l => rel l r) :=
    fun l hl => mem_filter.mpr ⟨memS hl, adj r l hl⟩
  let f : L ⊕ R → V := Sum.elim front back
  have injective : Function.Injective f := by
    rintro (l | r) (l' | r') h
    · exact congrArg Sum.inl (front.injective h)
    · exact (apart l r' h).elim
    · exact (apart l' r h.symm).elim
    · exact congrArg Sum.inr (back.injective h)
  let hom : Erdos64Parity.incidenceGraph rel →g G := ⟨f, by
    rintro (l | r) (l' | r') h
    · exact h.elim
    · exact h
    · exact (show G.Adj (front l') (back r) from h).symm
    · exact h.elim⟩
  have contained : Erdos64Parity.incidenceGraph rel ⊑ G := ⟨hom.toCopy injective⟩
  have no4' : ¬cycleGraph 4 ⊑ Erdos64Parity.incidenceGraph rel := fun h => no4 (h.trans contained)
  obtain ⟨Q, count, liftIncidence⟩ := Erdos64Parity.contract_pairs rel no4' S pairs included pairSize
  have lift (m : ℕ) (hm : 3 ≤ m) (hc : cycleGraph m ⊑ Q) : cycleGraph (2*m) ⊑ G :=
    (liftIncidence m hm hc).trans contained
  have positive (l : S) : 0 < Q.degree l := (count l).symm ▸ (mem_filter.mp l.prop).2
  have other (l : S) (h : l.val ≠ a) : 3 ≤ Q.degree l := by
    rcases leftDegrees l.val h with hz | h3
    · have hpos := positive l
      rw [count] at hpos
      omega
    · exact (count l).symm ▸ h3
  have hS : Nonempty S := by
    obtain ⟨r, l, hl⟩ := somePair
    exact ⟨⟨l, memS hl⟩⟩
  obtain ⟨z, normal⟩ : ∃ z : S, ∀ l ≠ z, 3 ≤ Q.degree l := by
    by_cases ha : a ∈ S
    · let z : S := ⟨a, ha⟩
      exact ⟨z, fun l h => other l (fun e => h (Subtype.ext e))⟩
    · exact ⟨hS.some, fun l _ => other l (fun e => ha (e ▸ l.prop))⟩
  have total : (∑ l : S, Q.degree l) ≤ 2 * Fintype.card R := by
    have hfilter (r : R) : S.filter (fun l => l ∈ pairs r) = pairs r := by
      ext l
      exact mem_filter.trans ⟨And.right, fun h => ⟨memS h, h⟩⟩
    calc
      _ = ∑ l : S, (univ.filter (fun r => l.val ∈ pairs r)).card := sum_congr rfl (fun l _ => count l)
      _ = ∑ l ∈ S, (univ.filter (fun r => l ∈ pairs r)).card := by rw [← sum_attach S]; rfl
      _ = ∑ r : R, (pairs r).card := by
        simpa only [bipartiteAbove, bipartiteBelow, hfilter] using
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun l r => l ∈ pairs r) (s := S) (t := univ)
      _ ≤ ∑ _r : R, 2 := by
        apply sum_le_sum
        intro r _
        by_cases h : (pairs r).Nonempty
        · exact (pairSize r h).le
        · simp [Finset.not_nonempty_iff_eq_empty.mp h]
      _ = _ := by simp [Nat.mul_comm]
  have lower : 3 * (Fintype.card S - 1) + Q.degree z ≤ (∑ l : S, Q.degree l) := by
    have le : (∑ _l ∈ (univ : Finset S).erase z, 3) ≤ ∑ l ∈ (univ : Finset S).erase z, Q.degree l :=
      sum_le_sum (fun l hl => normal l (mem_erase.mp hl).1)
    have hsum : (∑ l ∈ (univ : Finset S).erase z, Q.degree l) + Q.degree z = ∑ l : S, Q.degree l :=
      sum_erase_add _ _ (mem_univ z)
    have hc : (∑ _l ∈ (univ : Finset S).erase z, 3) = 3 * (Fintype.card S - 1) := by
      simp [Nat.mul_comm]
    have hz := positive z
    omega
  by_cases enough : 2 ≤ Q.degree z
  · exact ⟨S, inferInstance, Q, z, by omega, enough, normal, lift⟩
  have one : Q.degree z = 1 := by have := positive z; omega
  obtain ⟨y, adj, unique⟩ := Q.degree_eq_one_iff_existsUnique_adj.mp one
  let U : Set S := {x | x ≠ z}
  let b : U := ⟨y, adj.ne.symm⟩
  let H := Q.induce U
  have atMark : 2 ≤ H.degree b := by
    change 2 ≤ (Q.induce {x | x ≠ z}).degree b
    have eq := degree_remove_vertex Q z b
    rw [if_pos adj.symm] at eq
    have h := normal y adj.ne.symm
    have h' : 2 ≤ Q.degree b.val - 1 := by change 2 ≤ Q.degree y - 1; omega
    exact h'.trans (eq.symm.trans (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _))).le
  have away (w : U) (hw : w ≠ b) : 3 ≤ H.degree w := by
    have nd : ¬ Q.Adj w.val z := fun h => hw (Subtype.ext (unique _ h.symm))
    change 3 ≤ (Q.induce {x | x ≠ z}).degree w
    have eq := degree_remove_vertex Q z w
    rw [if_neg nd] at eq
    exact (normal w.val w.prop).trans (eq.symm.trans
      (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _))).le
  have size : Fintype.card U = Fintype.card S - 1 := by
    change Fintype.card {x : S // x ≠ z} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  exact ⟨U, inferInstance, H, b, by omega, atMark, away,
    fun m hm h => lift m hm (h.trans (SimpleGraph.Embedding.induce U).isContained)⟩

/-- Truncate the supplier class before applying pair selection. -/
private theorem choose_suppliers {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (small : Fintype.card L + Fintype.card R ≤ 64)
    (balance : Fintype.card L ≤ Fintype.card R)
    (a : L) (N : R → Finset L) (D : Finset R)
    (two : ∀ r, 2 ≤ (N r).card) (ordinary : ∀ r ∉ D, 3 ≤ (N r).card)
    (count : D.card ≤ 2) (room : Fintype.card L < Fintype.card R ∨ D = ∅)
    (adj : ∀ r l, l ∈ N r → G.Adj (front l) (back r)) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
      Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let k := min (Fintype.card L + 1) (Fintype.card R)
  obtain ⟨U, _, size⟩ := exists_subset_card_eq (s := (univ : Finset R)) (n := k)
    (by rw [card_univ]; exact min_le_right ..)
  have hU := (Fintype.card_coe U).trans size
  let D' : Finset U := univ.filter (fun r => r.val ∈ D)
  have hD : D'.card ≤ D.card := by
    apply card_le_card_of_injOn (fun r : U => r.val)
    · exact fun r h => (mem_filter.mp h).2
    · exact fun _ _ _ _ eq => Subtype.ext eq
  have enough : Fintype.card L < Fintype.card U ∨ (D' = ∅ ∧ Fintype.card L ≤ Fintype.card U) := by
    rcases room with h | hd
    · left; simp [hU, k, Nat.succ_le_of_lt h]
    · right
      refine ⟨by simp [D', hd], ?_⟩
      dsimp [k] at hU; omega
  obtain ⟨P, ne, sub, shape, degrees⟩ := select_marked_pairs
    (fun r : U => N r.val) D' a (fun r => two r.val)
    (fun r hr => ordinary r.val (fun h => hr (mem_filter.mpr ⟨mem_univ _, h⟩)))
    (hD.trans count) enough
  have cap : Fintype.card U ≤ 32 := by dsimp [k] at hU; omega
  exact project_to_21 G front ((Function.Embedding.subtype _).trans back)
    (fun l r => apart l r.val) cap a P ne (fun r l h => adj r.val l (sub r h)) shape degrees no4

/-- A square-free bipartite graph on at most 64 vertices, with at most two degree-two
vertices in one color, has a projection on at most 21 vertices with at most one degree-two
vertex. All cycles in the projection double in the original graph. -/
theorem marked_projection_64 {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (small : Fintype.card V ≤ 64)
    (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (same : C s = C t) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
      Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let V₀ (b : Bool) := {v : V // C v ≠ b}
  let V₁ (b : Bool) := {v : V // C v = b}
  have go (b : Bool) (balance : Fintype.card (V₀ b) ≤ Fintype.card (V₁ b))
      (choice : Fintype.card (V₀ b) < Fintype.card (V₁ b) ∨ b ≠ C s) :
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
    have count : D.card ≤ 2 := by
      apply le_trans _ (Finset.card_insert_le s {t} |>.trans (by simp))
      apply card_le_card_of_injOn (fun r : V₁ b => r.val)
      · intro r hr
        change r.val ∈ ({s, t} : Finset V)
        simpa only [mem_insert, mem_singleton] using (mem_filter.mp hr).2
      · exact fun _ _ _ _ eq => Subtype.ext eq
    have room : Fintype.card (V₀ b) < Fintype.card (V₁ b) ∨ D = ∅ := by
      rcases choice with h | h
      · exact Or.inl h
      · right
        apply eq_empty_iff_forall_notMem.mpr
        intro r hr
        rcases (mem_filter.mp hr).2 with eq | eq
        · exact h (r.prop.symm.trans (congrArg C eq))
        · exact h ((r.prop.symm.trans (congrArg C eq)).trans same.symm)
    have sides : Fintype.card (V₁ b) + Fintype.card (V₀ b) = Fintype.card V :=
      (Fintype.card_sum ..).symm.trans (Fintype.card_congr (Equiv.sumCompl (fun v => C v = b)))
    obtain ⟨a⟩ : Nonempty (V₀ b) := by
      by_cases hs : C s = b
      · obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (G.neighborFinset s).card by
          rw [card_neighborFinset_eq_degree]; omega)
        have edge := (G.mem_neighborFinset ..).mp hv
        exact ⟨⟨v, fun e => C.valid edge (hs.trans e.symm)⟩⟩
      · exact ⟨⟨s, hs⟩⟩
    exact choose_suppliers (L := V₀ b) (R := V₁ b) G (Function.Embedding.subtype _) (Function.Embedding.subtype _)
      (fun l r h => l.prop ((congrArg C h).trans r.prop)) (by omega) balance a N D
      all2 regular count room (fun _ _ h => (mem_filter.mp h).2) no4
  let b := C s
  by_cases lt : Fintype.card (V₀ b) < Fintype.card (V₁ b)
  · exact go b lt.le (Or.inl lt)
  · have h0 : Fintype.card (V₀ (!b)) = Fintype.card (V₁ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    have h1 : Fintype.card (V₁ (!b)) = Fintype.card (V₀ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    apply go (!b) (by omega) (Or.inr ?_)
    change (!b) ≠ b
    cases b <;> decide

/-- The order-21 finite assertion yields a 32-cycle in the marked bipartite graph. -/
theorem cycle32_of_near21 {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (small : Fintype.card V ≤ 64)
    (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (same : C s = C t) (no4 : ¬cycleGraph 4 ⊑ G)
    (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (near21 : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W ≤ 21 → 2 ≤ H.degree z → (∀ w ≠ z, 3 ≤ H.degree w) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) : cycleGraph 32 ⊑ G := by
  classical
  obtain ⟨W, fin, H, z, size, lower, away, lift⟩ :=
    marked_projection_64 G s t C small ds dt ordinary same no4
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

end Erdos64MarkedProjection
