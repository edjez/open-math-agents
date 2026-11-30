import Erdos64MixedMarks
import Erdos64SmallEnumeration

/-! A bounded independent supplier set projects to the one-defect finite theorem. -/

namespace Erdos64SmallDefectIndependent

open Finset SimpleGraph
open scoped Classical

universe u
variable {V : Type u} [Fintype V]

/-- One supplier may have only two eligible neighbors. The other suppliers
have at least three, and any additional neighbors outside the allowed sets are harmless. -/
theorem of_one_weak_row (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V)
    (nonempty : S.Nonempty) (apart : Disjoint S T) (enough : T.card ≤ S.card)
    (small : T.card ≤ 32) (weak : V) (N : S → Finset T)
    (adj : ∀ r l, l ∈ N r → G.Adj l.val r.val)
    (two : ∀ r, 2 ≤ (N r).card) (three : ∀ r : S, r.val ≠ weak → 3 ≤ (N r).card)
    (checked : Erdos64SmallEnumeration.FiniteClaim 21) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases square : cycleGraph 4 ⊑ G
  · exact Or.inl square
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨receiver, _⟩ := card_pos.mp ((by decide : 0 < 2).trans_le (two ⟨x,hx⟩))
  obtain ⟨U, sub, card⟩ := exists_subset_card_eq enough
  let incl (r : U) : S := ⟨r.val, sub r.prop⟩
  let D := (univ : Finset U).filter fun r => r.val = weak
  have one : D.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    exact fun r hr q hq => Subtype.ext ((mem_filter.mp hr).2.trans (mem_filter.mp hq).2.symm)
  have same : Fintype.card U = Fintype.card T := by simpa using card
  obtain ⟨P, ne, allowed, shape, degrees⟩ := Erdos64MixedMarks.select_weighted_pairs
    (fun r => N (incl r)) D receiver (fun r => two (incl r))
    (fun r h => three (incl r) (fun e => h (mem_filter.mpr ⟨mem_univ _, e⟩))) (by omega)
  let front : T ↪ V := Function.Embedding.subtype _
  let back : U ↪ V := Function.Embedding.subtype _
  have separate (l : T) (r : U) : front l ≠ back r := by
    intro eq
    have same : l.val = r.val := eq
    exact Finset.disjoint_left.mp apart (sub r.prop) (same ▸ l.prop)
  obtain ⟨W, fin, H, z, bound, dz, normal, lift⟩ := Erdos64MarkedProjection.project_to_21
    G front back separate (by simpa [same] using small) receiver P ne
    (fun r l hl => adj (incl r) l (allowed r hl)) shape degrees square
  rcases Erdos64SmallEnumeration.of_finiteClaim H checked z bound dz normal with c | c | c
  · exact Or.inr (Or.inl (lift 4 (by decide) c))
  · exact Or.inr (Or.inr (Or.inl (lift 8 (by decide) c)))
  · exact Or.inr (Or.inr (Or.inr (lift 16 (by decide) c)))

/-- A nonempty set of degree-three-or-higher suppliers with at most 32 receivers,
and at least as many suppliers as receivers, forces a bounded dyadic cycle. -/
theorem of_suppliers (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V)
    (nonempty : S.Nonempty) (apart : Disjoint S T) (enough : T.card ≤ S.card)
    (small : T.card ≤ 32) (degree : ∀ x ∈ S, 3 ≤ G.degree x)
    (covers : ∀ x ∈ S, ∀ v, G.Adj x v → v ∈ T)
    (checked : Erdos64SmallEnumeration.FiniteClaim 21) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  obtain ⟨x, hx⟩ := nonempty
  let N (r : S) := (univ : Finset T).filter fun l => G.Adj l.val r.val
  have counts (r : S) : (N r).card = G.degree r.val := by
    rw [← card_neighborFinset_eq_degree]
    apply card_bij (fun (l : T) _ => l.val)
    · exact fun l hl => (G.mem_neighborFinset ..).mpr (mem_filter.mp hl).2.symm
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro w hw
      have e := (G.mem_neighborFinset ..).mp hw
      exact ⟨⟨w, covers r.val r.prop w e⟩, mem_filter.mpr ⟨mem_univ _, e.symm⟩, rfl⟩
  have lower (r : S) : 3 ≤ (N r).card := (counts r).symm ▸ degree r.val r.prop
  exact of_one_weak_row G S T ⟨x,hx⟩ apart enough small x N (fun _ _ h => (mem_filter.mp h).2)
    (fun r => (by decide : 2 ≤ 3).trans (lower r)) (fun r _ => lower r) checked

/-- One receiver may be discarded when at most one of its adjacent suppliers
has degree exactly three. -/
theorem of_discarded_receiver (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V)
    (nonempty : S.Nonempty) (apart : Disjoint S T) (enough : T.card ≤ S.card)
    (small : T.card ≤ 32) (y weak : V) (discard : y ∉ T)
    (covers : ∀ x ∈ S, ∀ v, G.Adj x v → v = y ∨ v ∈ T)
    (minimum : ∀ x ∈ S, 3 ≤ G.degree x)
    (regular : ∀ x ∈ S, x ≠ weak → G.Adj x y → 4 ≤ G.degree x)
    (checked : Erdos64SmallEnumeration.FiniteClaim 21) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  let N (r : S) := (univ : Finset T).filter fun l => G.Adj l.val r.val
  have counts (r : S) : (N r).card = ((G.neighborFinset r.val).erase y).card := by
    apply card_bij (fun (l : T) _ => l.val)
    · intro l hl
      exact mem_erase.mpr ⟨fun e => discard (e ▸ l.prop),
        (G.mem_neighborFinset ..).mpr (mem_filter.mp hl).2.symm⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro w hw
      obtain ⟨diff, hn⟩ := mem_erase.mp hw
      have e := (G.mem_neighborFinset ..).mp hn
      have ht := (covers r.val r.prop w e).resolve_left diff
      exact ⟨⟨w,ht⟩, mem_filter.mpr ⟨mem_univ _, e.symm⟩, rfl⟩
  have lower (r : S) : 2 ≤ (N r).card := by
    rw [counts r]
    have h := minimum r.val r.prop
    rw [← card_neighborFinset_eq_degree] at h
    by_cases mem : y ∈ G.neighborFinset r.val
    · have := card_erase_add_one mem
      omega
    · rw [erase_eq_of_notMem mem]
      omega
  apply of_one_weak_row G S T nonempty apart enough small weak N (fun _ _ h => (mem_filter.mp h).2)
    lower _ checked
  intro r diff
  rw [counts r]
  by_cases mem : y ∈ G.neighborFinset r.val
  · have h := regular r.val r.prop diff ((G.mem_neighborFinset ..).mp mem)
    rw [← card_neighborFinset_eq_degree] at h
    have := card_erase_add_one mem
    omega
  · rw [erase_eq_of_notMem mem, card_neighborFinset_eq_degree]
    exact minimum r.val r.prop

/-- A Hall-deficient shore after deleting the apex remains feasible when the
apex is restored as a receiver. -/
theorem of_apex_hall_witness (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (S T : Finset V) (apart : Disjoint S T) (outside : z ∉ S)
    (deficient : T.card < S.card) (covers : ∀ x ∈ S, ∀ v, G.Adj x v → v = z ∨ v ∈ T)
    (degree : ∀ x ∈ S, 3 ≤ G.degree x) (size : Fintype.card V ≤ 65)
    (checked : Erdos64SmallEnumeration.FiniteClaim 21) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  let receivers := insert z T
  have separate : Disjoint S receivers := by
    apply Finset.disjoint_left.mpr
    intro x hx hr
    rcases mem_insert.mp hr with rfl | ht
    · exact outside hx
    · exact Finset.disjoint_left.mp apart hx ht
  have enough : receivers.card ≤ S.card := (card_insert_le z T).trans deficient
  have bound := card_le_univ (S ∪ receivers)
  rw [card_union_of_disjoint separate] at bound
  apply of_suppliers G S receivers (card_pos.mp (by omega)) separate enough (by omega) degree _ checked
  intro x hx v edge
  exact mem_insert.mpr (covers x hx v edge)

/-- In a graph of order at most 65, an independent set containing at least half
the vertices supplies all of its neighbors in a set of order at most 32. -/
theorem of_independent_half (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (nonempty : S.Nonempty) (indep : G.IsIndepSet (S : Set V))
    (half : Fintype.card V ≤ 2*S.card) (size : Fintype.card V ≤ 65)
    (degree : ∀ x ∈ S, 3 ≤ G.degree x) (checked : Erdos64SmallEnumeration.FiniteClaim 21) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  have count : (univ \ S).card = Fintype.card V - S.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  apply of_suppliers G S (univ \ S) nonempty
    (Finset.disjoint_left.mpr (fun _ hx ht => (mem_sdiff.mp ht).2 hx))
    (by omega) (by omega) degree _ checked
  intro x hx v edge
  exact mem_sdiff.mpr ⟨mem_univ _, fun hv => indep hx hv edge.ne edge⟩

/-- A large independent color class after deleting an apex supplies a one-defect projection. -/
theorem of_apex_large_color (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (C : (G.induce {x | x ≠ z}).Coloring Bool) (b : Bool)
    (large : Fintype.card V ≤ 2 * Fintype.card {y // C y = b})
    (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 65)
    (checked : Erdos64SmallEnumeration.FiniteClaim 21) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  let S := {y // C y = b}
  let emb : S ↪ V := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  let shore := (univ : Finset S).map emb
  have card : shore.card = Fintype.card S := by simp [shore]
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨z⟩
  have nonempty : shore.Nonempty := card_pos.mp (by change Fintype.card V ≤ 2 * Fintype.card S at large; omega)
  apply of_independent_half G shore nonempty _ (by simpa [card, S] using large) size
    (fun x _ => minimum x) checked
  rintro x hx y hy _ edge
  obtain ⟨a, _, rfl⟩ := mem_map.mp hx
  obtain ⟨c, _, rfl⟩ := mem_map.mp hy
  exact C.valid (show (G.induce {x | x ≠ z}).Adj a.val c.val from edge) (a.prop.trans c.prop.symm)

/-- In even order the graph left after removing the apex has an odd number of vertices. -/
theorem of_even_apex (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (bip : (G.induce {x | x ≠ z}).IsBipartite) (even : Even (Fintype.card V))
    (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 65)
    (checked : Erdos64SmallEnumeration.FiniteClaim 21) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  let Y := {x : V // x ≠ z}
  let C : (G.induce {x | x ≠ z}).Coloring Bool := bip.toColoring (by simp)
  have countY : Fintype.card Y = Fintype.card V - 1 := by
    change Fintype.card {x : V // ¬x = z} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have parts : Fintype.card {y : Y // C y = true} + Fintype.card {y : Y // C y = false} =
      Fintype.card Y := by
    simpa only [Bool.not_eq_true] using (Fintype.card_sum ..).symm.trans
      (Fintype.card_congr (Equiv.sumCompl (fun y : Y => C y = true)))
  obtain ⟨k, hk⟩ := even
  by_cases h : Fintype.card V ≤ 2 * Fintype.card {y : Y // C y = true}
  · exact of_apex_large_color G z C true h minimum size checked
  · have lower : Fintype.card V ≤ 2 * Fintype.card {y : Y // C y = false} := by omega
    exact of_apex_large_color G z C false lower minimum size checked

/-- Three cubic neighbors of an apex split across two colors with at most one
on one shore, so one weak eligible row suffices. -/
theorem of_few_cubic_neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (bip : (G.induce {x | x ≠ z}).IsBipartite)
    (few : ((G.neighborFinset z).filter (fun x => G.degree x = 3)).card ≤ 3)
    (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 65)
    (checked : Erdos64SmallEnumeration.FiniteClaim 21) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  let C : (G.induce {x | x ≠ z}).Coloring Bool := bip.toColoring (by simp)
  let color (v : V) : Bool := if hv : v = z then false else C ⟨v,hv⟩
  let A (b : Bool) := univ.filter (fun v : V => v ≠ z ∧ color v = b)
  have mem (b : Bool) (v : V) : v ∈ A b ↔ v ≠ z ∧ color v = b := by simp [A]
  have dis (b : Bool) : Disjoint (A b) (A (!b)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have e := ((mem b x).mp hx).2.symm.trans ((mem (!b) x).mp hy).2
    cases b <;> contradiction
  have cover (b : Bool) (x : V) (hx : x ∈ A b) (y : V) (hxy : G.Adj x y) :
      y = z ∨ y ∈ A (!b) := by
    by_cases hy : y = z
    · exact Or.inl hy
    right
    obtain ⟨hz, hc⟩ := (mem b x).mp hx
    have edge : (G.induce {v | v ≠ z}).Adj ⟨x,hz⟩ ⟨y,hy⟩ := hxy
    have ne : color x ≠ color y := by simpa only [color, dif_neg hz, dif_neg hy] using C.valid edge
    apply (mem (!b) y).mpr
    refine ⟨hy, ?_⟩
    cases b <;> cases h : color y <;> simp_all
  have union : A true ∪ A false = univ.erase z := by
    ext x
    simp only [mem_union, mem, mem_erase, mem_univ, and_true]
    cases color x <;> simp
  have disTF : Disjoint (A true) (A false) := dis true
  have counts : (A true).card + (A false).card + 1 = Fintype.card V := by
    have h := congrArg Finset.card union
    rw [card_union_of_disjoint disTF, card_erase_of_mem (mem_univ z), card_univ] at h
    have positive := G.degree_lt_card_verts z
    omega
  have independent (b : Bool) : G.IsIndepSet (A b : Set V) := by
    intro x hx y hy _ edge
    rcases cover b x hx y edge with eq | away
    · exact ((mem b y).mp hy).1 eq
    · exact Finset.disjoint_left.mp (dis b) hy away
  have pos := G.degree_lt_card_verts z
  have deg := minimum z
  by_cases left : Fintype.card V ≤ 2 * (A true).card
  · exact of_independent_half G (A true) (card_pos.mp (by omega)) (independent true) left size
      (fun x _ => minimum x) checked
  by_cases right : Fintype.card V ≤ 2 * (A false).card
  · exact of_independent_half G (A false) (card_pos.mp (by omega)) (independent false) right size
      (fun x _ => minimum x) checked
  let vulnerable := (G.neighborFinset z).filter (fun x => G.degree x = 3)
  let near (b : Bool) := A b ∩ vulnerable
  have separate : Disjoint (near true) (near false) := disTF.mono
    (inter_subset_left (s₂ := vulnerable)) (inter_subset_left (s₂ := vulnerable))
  have bound : (near true).card + (near false).card ≤ 3 := by
    have subset : near true ∪ near false ⊆ vulnerable :=
      union_subset inter_subset_right inter_subset_right
    have card := card_le_card subset
    rw [card_union_of_disjoint separate] at card
    exact card.trans few
  obtain ⟨b, one⟩ : ∃ b : Bool, (near b).card ≤ 1 := by
    by_cases e : (near true).card ≤ 1
    · exact ⟨true,e⟩
    · exact ⟨false, by omega⟩
  obtain ⟨weak, only⟩ : ∃ w : V, ∀ v ∈ near b, v = w := by
    by_cases has : (near b).Nonempty
    · obtain ⟨w,hw⟩ := has
      exact ⟨w, fun v hv => Finset.card_le_one.mp one v hv w hw⟩
    · exact ⟨z, fun v hv => (has ⟨v,hv⟩).elim⟩
  apply of_discarded_receiver G (A b) (A (!b)) (card_pos.mp (by cases b <;> omega)) (dis b)
    (by cases b <;> simp <;> omega) (by cases b <;> simp <;> omega) z weak
    (fun h => ((mem (!b) z).mp h).1 rfl) (cover b) (fun x _ => minimum x) _ checked
  intro x hx different edge
  by_contra! smaller
  have base := minimum x
  have deg3 : G.degree x = 3 := by omega
  exact different (only x (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr edge.symm, deg3⟩⟩))

theorem of_cubic_apex (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (bip : (G.induce {x | x ≠ z}).IsBipartite) (cubic : G.degree z ≤ 3)
    (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 65)
    (checked : Erdos64SmallEnumeration.FiniteClaim 21) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  apply of_few_cubic_neighbors G z bip _ minimum size checked
  exact (card_filter_le ..).trans ((G.card_neighborFinset_eq_degree z).le.trans cubic)

end Erdos64SmallDefectIndependent
