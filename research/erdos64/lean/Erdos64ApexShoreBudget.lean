import Erdos64MixedMarks
import Erdos64BipartiteBudget

/-! Transfer a one-defect census to weighted supplier sets, independent sets, and bipartizing vertices. -/

namespace Erdos64ApexShoreBudget

open Finset SimpleGraph
open scoped Classical

universe u
variable {V : Type u} [Fintype V]

/-- One tagged vertex may have degree two. -/
def Near (L : ℕ) : Prop :=
  ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
    Fintype.card W ≤ L → 2 ≤ H.degree z → (∀ w ≠ z, 3 ≤ H.degree w) →
    cycleGraph 4 ⊑ H ∨ cycleGraph 8 ⊑ H ∨ cycleGraph 16 ⊑ H

variable {L : ℕ}

private theorem project_to_budget {V Left R : Type u} [Fintype V] [Fintype Left] [Fintype R]
    (G : SimpleGraph V) (front : Left ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (cap : Fintype.card R ≤ ((3*L+1)/2))
    (a : Left) (pairs : R → Finset Left) (somePair : ∃ r, (pairs r).Nonempty)
    (adj : ∀ r l, l ∈ pairs r → G.Adj (front l) (back r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2)
    (leftDegrees : ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (z : W),
      Fintype.card W ≤ L ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  obtain ⟨W, fw, H, dh, z, edges, low, away, lift⟩ :=
    Erdos64BipartiteBudget.contract_budget G front back apart a pairs somePair adj pairSize leftDegrees no4
  have bound : 3 * Fintype.card W ≤ 2 * H.edgeFinset.card + 1 := by
    by_cases two : H.degree z = 2
    · have eq := Erdos64BipartiteBudget.sum_excess H z two away
      omega
    · have three (w : W) : 3 ≤ H.degree w := by
        by_cases eq : w = z
        · subst w; omega
        · exact away w eq
      have : 3 * Fintype.card W ≤ 2 * H.edgeFinset.card := calc
        _ = ∑ _w : W, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ w, H.degree w := sum_le_sum (fun w _ => three w)
        _ = _ := H.sum_degrees_eq_twice_card_edges
      omega
  exact ⟨W,fw,H,dh,z,by omega,low,away,lift⟩

/-- One supplier may have only two eligible neighbors. The other suppliers
have at least three, and any additional neighbors outside the allowed sets are harmless. -/
theorem of_one_weak_row (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V)
    (nonempty : S.Nonempty) (apart : Disjoint S T) (enough : T.card ≤ S.card)
    (small : T.card ≤ ((3*L+1)/2)) (weak : V) (N : S → Finset T)
    (adj : ∀ r l, l ∈ N r → G.Adj l.val r.val)
    (two : ∀ r, 2 ≤ (N r).card) (three : ∀ r : S, r.val ≠ weak → 3 ≤ (N r).card)
    (checked : Near.{u} L) :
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
  obtain ⟨W, fin, H, dH, z, bound, dz, normal, lift⟩ := project_to_budget
    G front back separate (by simpa [same] using small) receiver P ne
    (fun r l hl => adj (incl r) l (allowed r hl)) shape degrees square
  rcases checked W H z bound dz normal with c | c | c
  · exact Or.inr (Or.inl (lift 4 (by decide) c))
  · exact Or.inr (Or.inr (Or.inl (lift 8 (by decide) c)))
  · exact Or.inr (Or.inr (Or.inr (lift 16 (by decide) c)))

/-- All retained suppliers may be used when their weighted selection budget fits. -/
theorem of_weighted_shores (G : SimpleGraph V) [DecidableRel G.Adj] (S T D : Finset V)
    (receiver : T.Nonempty) (apart : Disjoint S T) (small : S.card ≤ ((3*L+1)/2))
    (budget : 2*T.card + D.card < 2*S.card + 2)
    (two : ∀ r ∈ S, 2 ≤ (T ∩ G.neighborFinset r).card)
    (regular : ∀ r ∈ S, r ∉ D → 3 ≤ (T ∩ G.neighborFinset r).card)
    (checked : Near.{u} L) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases square : cycleGraph 4 ⊑ G
  · exact Or.inl square
  obtain ⟨x,hx⟩ := receiver
  let N (r : S) := (univ : Finset T).filter fun l => G.Adj l.val r.val
  have counts (r : S) : (N r).card = (T ∩ G.neighborFinset r.val).card := by
    apply card_bij (fun (l : T) _ => l.val)
    · exact fun l hl => mem_inter.mpr ⟨l.prop, (G.mem_neighborFinset ..).mpr (mem_filter.mp hl).2.symm⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro w hw
      obtain ⟨ht,he⟩ := mem_inter.mp hw
      exact ⟨⟨w,ht⟩,mem_filter.mpr ⟨mem_univ _, ((G.mem_neighborFinset ..).mp he).symm⟩, rfl⟩
  let weak := (univ : Finset S).filter fun r => r.val ∈ D
  have card : weak.card ≤ D.card := by
    apply card_le_card_of_injOn (fun r : S => r.val)
    · exact fun r h => (mem_filter.mp h).2
    · exact fun _ _ _ _ eq => Subtype.ext eq
  obtain ⟨P, ne, allowed, shape, degrees⟩ := Erdos64MixedMarks.select_weighted_pairs
    N weak ⟨x,hx⟩ (fun r => (counts r).symm ▸ two r.val r.prop)
    (fun r h => (counts r).symm ▸ regular r.val r.prop (fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)))
    (by simp only [Fintype.card_coe]; omega)
  let front : T ↪ V := Function.Embedding.subtype _
  let back : S ↪ V := Function.Embedding.subtype _
  have separate (l : T) (r : S) : front l ≠ back r := by
    intro eq
    have same : l.val = r.val := eq
    exact Finset.disjoint_left.mp apart r.prop (same ▸ l.prop)
  obtain ⟨W, fin, H, dH, z, bound, dz, normal, lift⟩ := project_to_budget
    G front back separate (by simpa only [Fintype.card_coe] using small) ⟨x,hx⟩ P ne
    (fun r l h => (mem_filter.mp (allowed r h)).2) shape degrees square
  rcases checked W H z bound dz normal with c | c | c
  · exact Or.inr (Or.inl (lift 4 (by decide) c))
  · exact Or.inr (Or.inr (Or.inl (lift 8 (by decide) c)))
  · exact Or.inr (Or.inr (Or.inr (lift 16 (by decide) c)))

/-- A nonempty set of degree-three-or-higher suppliers with at most the supplier budget in receivers,
and at least as many suppliers as receivers, forces a bounded dyadic cycle. -/
theorem of_suppliers (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V)
    (nonempty : S.Nonempty) (apart : Disjoint S T) (enough : T.card ≤ S.card)
    (small : T.card ≤ ((3*L+1)/2)) (degree : ∀ x ∈ S, 3 ≤ G.degree x)
    (covers : ∀ x ∈ S, ∀ v, G.Adj x v → v ∈ T)
    (checked : Near.{u} L) :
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
    (small : T.card ≤ ((3*L+1)/2)) (y weak : V) (discard : y ∉ T)
    (covers : ∀ x ∈ S, ∀ v, G.Adj x v → v = y ∨ v ∈ T)
    (minimum : ∀ x ∈ S, 3 ≤ G.degree x)
    (regular : ∀ x ∈ S, x ≠ weak → G.Adj x y → 4 ≤ G.degree x)
    (checked : Near.{u} L) :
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
    (degree : ∀ x ∈ S, 3 ≤ G.degree x) (size : Fintype.card V ≤ 2*((3*L+1)/2)+1)
    (checked : Near.{u} L) :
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

/-- An independent set containing at least half the vertices supplies all neighbors in its complement. -/
theorem of_independent_half (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (nonempty : S.Nonempty) (indep : G.IsIndepSet (S : Set V))
    (half : Fintype.card V ≤ 2*S.card) (size : Fintype.card V ≤ 2*((3*L+1)/2)+1)
    (degree : ∀ x ∈ S, 3 ≤ G.degree x) (checked : Near.{u} L) :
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
    (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 2*((3*L+1)/2)+1)
    (checked : Near.{u} L) :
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
    (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 2*((3*L+1)/2)+1)
    (checked : Near.{u} L) :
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

/-- Use a single weak row on the balanced shores, or use the apex as an extra supplier. -/
private theorem of_cubic_neighbor_bounds (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (bip : (G.induce {x | x ≠ z}).IsBipartite)
    (few : ((G.neighborFinset z).filter (fun x => G.degree x = 3)).card ≤ 3 ∨
      (Fintype.card V ≤ 2*((3*L+1)/2) ∧ ((G.neighborFinset z).filter (fun x => G.degree x = 3)).card ≤ 7))
    (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 2*((3*L+1)/2)+1)
    (checked : Near.{u} L) :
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
  have bound : (near true).card + (near false).card ≤ vulnerable.card := by
    have subset : near true ∪ near false ⊆ vulnerable :=
      union_subset inter_subset_right inter_subset_right
    have card := card_le_card subset
    rw [card_union_of_disjoint separate] at card
    exact card
  obtain ⟨b, best⟩ : ∃ b : Bool, (near b).card ≤ (near (!b)).card := by
    by_cases e : (near true).card ≤ (near false).card
    · exact ⟨true,e⟩
    · exact ⟨false, Nat.le_of_not_ge e⟩
  have total : (near b).card + (near (!b)).card ≤ vulnerable.card := by
    cases b <;> simp <;> omega
  change vulnerable.card ≤ 3 ∨ (Fintype.card V ≤ 2*((3*L+1)/2) ∧ vulnerable.card ≤ 7) at few
  by_cases one : (near b).card ≤ 1
  · obtain ⟨weak, only⟩ : ∃ w : V, ∀ v ∈ near b, v = w := by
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

  have tight : Fintype.card V ≤ 2*((3*L+1)/2) ∧ vulnerable.card ≤ 7 := few.resolve_left (by omega)
  let T := A (!b)
  let S := insert z (A b)
  let D := if (near (!b)).card < 3 then insert z (near b) else near b
  have other : z ∉ T := fun h => ((mem (!b) z).mp h).1 rfl
  have sz : S.card = (A b).card + 1 :=
    card_insert_of_notMem (fun h => ((mem b z).mp h).1 rfl)
  have equal : T.card = (A b).card := by dsimp only [T]; cases b <;> simp <;> omega
  have weakBound : D.card ≤ 3 := by
    dsimp only [D]
    split
    · have h := card_insert_le z (near b)
      omega
    · omega
  have noOverlap : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    rcases mem_insert.mp hx with rfl | ha
    · exact other ht
    · exact Finset.disjoint_left.mp (dis b) ha ht
  have rootLower : (near (!b)).card ≤ (T ∩ G.neighborFinset z).card := by
    apply card_le_card
    exact fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_filter.mp (mem_inter.mp h).2).1⟩
  have normal (r : V) (hr : r ∈ A b) : T ∩ G.neighborFinset r = (G.neighborFinset r).erase z := by
    ext w
    rw [mem_inter, mem_erase]
    constructor
    · exact fun h => ⟨fun e => other (e ▸ h.1), h.2⟩
    · exact fun h => ⟨(cover b r hr w ((G.mem_neighborFinset ..).mp h.2)).resolve_left h.1,h.2⟩
  have present : T.Nonempty := by
    have h : (T ∩ G.neighborFinset z).card ≤ T.card := card_le_card inter_subset_left
    exact card_pos.mp (by omega)
  apply of_weighted_shores G S T D present
    noOverlap (by cases b <;> omega) (by omega) _ _ checked
  · intro r hr
    rcases mem_insert.mp hr with rfl | ha
    · omega
    · rw [normal r ha]
      have base := minimum r
      rw [← card_neighborFinset_eq_degree] at base
      by_cases hn : z ∈ G.neighborFinset r
      · have := card_erase_add_one hn
        omega
      · rw [erase_eq_of_notMem hn]
        omega
  · intro r hr outside
    rcases mem_insert.mp hr with rfl | ha
    · by_cases lw : (near (!b)).card < 3
      · exact (outside (by simp [D,lw])).elim
      · omega
    · rw [normal r ha]
      by_cases hn : z ∈ G.neighborFinset r
      · have base := minimum r
        have greater : 4 ≤ G.degree r := by
          by_contra! h
          have e : G.degree r = 3 := by omega
          have member : r ∈ near b := mem_inter.mpr ⟨ha, mem_filter.mpr
            ⟨(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hn).symm,e⟩⟩
          apply outside
          dsimp only [D]
          split
          · exact mem_insert_of_mem member
          · exact member
        rw [← card_neighborFinset_eq_degree] at greater
        have := card_erase_add_one hn
        omega
      · rw [erase_eq_of_notMem hn, card_neighborFinset_eq_degree]
        exact minimum r

/-- Three cubic neighbors of an apex split across two colors with at most one
on one shore, so one weak eligible row suffices. -/
theorem of_few_cubic_neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (bip : (G.induce {x | x ≠ z}).IsBipartite)
    (few : ((G.neighborFinset z).filter (fun x => G.degree x = 3)).card ≤ 3)
    (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 2*((3*L+1)/2)+1)
    (checked : Near.{u} L) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  exact of_cubic_neighbor_bounds G z bip (Or.inl few) minimum size checked

/-- Seven cubic neighbors suffice through twice the supplier budget by retaining an extra supplier. -/
theorem of_seven_cubic_neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (bip : (G.induce {x | x ≠ z}).IsBipartite)
    (few : ((G.neighborFinset z).filter (fun x => G.degree x = 3)).card ≤ 7)
    (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 2*((3*L+1)/2))
    (checked : Near.{u} L) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  exact of_cubic_neighbor_bounds G z bip (Or.inr ⟨size,few⟩) minimum (by omega) checked

theorem of_cubic_apex (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (bip : (G.induce {x | x ≠ z}).IsBipartite) (cubic : G.degree z ≤ 3)
    (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 2*((3*L+1)/2)+1)
    (checked : Near.{u} L) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  apply of_few_cubic_neighbors G z bip _ minimum size checked
  exact (card_filter_le ..).trans ((G.card_neighborFinset_eq_degree z).le.trans cubic)

theorem of_apex_degree_le_seven (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (bip : (G.induce {x | x ≠ z}).IsBipartite) (degree : G.degree z ≤ 7)
    (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 2*((3*L+1)/2))
    (checked : Near.{u} L) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  apply of_seven_cubic_neighbors G z bip _ minimum size checked
  exact (card_filter_le ..).trans ((G.card_neighborFinset_eq_degree z).le.trans degree)

end Erdos64ApexShoreBudget
