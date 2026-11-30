import Erdos64WeightedNeighbors

/-! In a minimum-order counterexample, deleting an apex to obtain a bipartite
 graph leaves balanced shores. The apex has at least four cubic neighbors in
 each shore of every proper two-coloring. -/

namespace Erdos64WeightedApex
open Finset SimpleGraph
open scoped Classical
universe u

/-- The vertices of the indicated color in the graph obtained by deleting z. -/
def shore {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (z : V)
    (C : (G.induce {x | x ≠ z}).Coloring Bool) (b : Bool) : Finset V :=
  (univ.filter (fun x : {v : V // v ≠ z} => C x = b)).map (Function.Embedding.subtype _)

/-- Every two-coloring after deletion has equally many vertices of each color,
and the apex has at least four neighbors of degree three in each color. -/
theorem apex_shores {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) (C : (G.induce {x | x ≠ z}).Coloring Bool)
    (minimum : ∀ w, 3 ≤ G.degree w)
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) :
    (shore G z C false).card = (shore G z C true).card ∧
    ∀ b, 4 ≤ ((shore G z C b ∩ G.neighborFinset z).filter (fun w => G.degree w = 3)).card := by
  classical
  let A := shore G z C
  let near (b : Bool) := ((A b ∩ G.neighborFinset z).filter (fun w => G.degree w = 3))
  change (A false).card = (A true).card ∧ ∀ b, 4 ≤ (near b).card
  have member (b : Bool) (w : V) : w ∈ A b ↔ ∃ h : w ≠ z, C ⟨w,h⟩ = b := by
    constructor
    · intro h
      obtain ⟨⟨x,hx⟩, inColor, rfl⟩ := mem_map.mp h
      exact ⟨hx,(mem_filter.mp inColor).2⟩
    · rintro ⟨h, hc⟩
      exact mem_map.mpr ⟨⟨w,h⟩, mem_filter.mpr ⟨mem_univ _,hc⟩,rfl⟩
  have rootOutside (b : Bool) : z ∉ A b := fun h => ((member b _).mp h).choose rfl
  have different (b : Bool) {x : V} (hx : x ∈ A b) : x ∉ A (!b) := by
    rintro hy
    obtain ⟨h,hc⟩ := (member b x).mp hx
    obtain ⟨_,hd⟩ := (member (!b) x).mp hy
    cases b <;> simp_all
  have cover (b : Bool) {x : V} (hx : x ∈ A b) : G.neighborFinset x ⊆ insert z (A (!b)) := by
    intro y hy
    by_cases hz : y = z
    · exact hz ▸ mem_insert_self ..
    obtain ⟨hxz,hc⟩ := (member b _).mp hx
    have e : (G.induce {w | w ≠ z}).Adj ⟨x,hxz⟩ ⟨y,hz⟩ := (G.mem_neighborFinset ..).mp hy
    apply mem_insert_of_mem
    apply (member (!b) y).mpr
    exact ⟨hz, by have hn := C.valid e; cases b <;> cases h : C ⟨y,hz⟩ <;> simp_all⟩
  have balance (b : Bool) : (A b).card ≤ (A (!b)).card := by
    let T := insert z (A (!b))
    let U := univ.filter (fun v => v ∉ T ∧ 3 ≤ (G.neighborFinset v ∩ T).card)
    have sub : A b ⊆ U := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · exact fun h => (mem_insert.mp h).elim ((member b _).mp hx).choose (different b hx)
      · rw [inter_eq_left.mpr (cover b hx), card_neighborFinset_eq_degree]
        exact minimum x
    have ub := Erdos64WeightedNeighbors.cut G bad small T (insert_nonempty ..)
    have hs := card_le_card sub
    change 2 * U.card + _ + 2 ≤ 2 * T.card at ub
    have size : T.card = (A (!b)).card + 1 := card_insert_of_notMem (rootOutside _)
    omega
  have equal (b : Bool) : (A b).card = (A (!b)).card :=
    le_antisymm (balance b) (by simpa using balance (!b))
  have nonempty (b : Bool) : (A b).Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.neighborFinset z).card by
      rw [card_neighborFinset_eq_degree]; have := minimum z; omega)
    have hz := ((G.mem_neighborFinset ..).mp hx).ne.symm
    let c := C ⟨x,hz⟩
    have h := card_pos.mpr (show (A c).Nonempty from ⟨x,(member c x).mpr ⟨hz,rfl⟩⟩)
    apply card_pos.mp
    have same := equal false
    change (A false).card = (A true).card at same
    cases hc : c <;> rw [hc] at h <;> cases b <;> omega
  have lower (b : Bool) :
      2 ≤ (near b).card ∧
      (2 ≤ (G.neighborFinset z ∩ A (!b)).card → 3 ≤ (near b).card) ∧
      (3 ≤ (G.neighborFinset z ∩ A (!b)).card → 4 ≤ (near b).card) := by
    let T := A (!b)
    let U := univ.filter (fun v => v ∉ T ∧ 3 ≤ (G.neighborFinset v ∩ T).card)
    let D := univ.filter (fun v => v ∉ T ∧ (G.neighborFinset v ∩ T).card = 2)
    have sizes (x : V) (hx : x ∈ A b) :
        (G.neighborFinset x ∩ T).card = G.degree x - (if G.Adj z x then 1 else 0) := by
      have eq : G.neighborFinset x ∩ T = (G.neighborFinset x).erase z := by
        ext y
        rw [mem_inter,mem_erase]
        constructor
        · exact fun h => ⟨fun e => rootOutside _ (e ▸ h.2), h.1⟩
        · exact fun h => ⟨h.2,(mem_insert.mp (cover b hx h.2)).resolve_left h.1⟩
      rw [eq]
      by_cases h : G.Adj z x
      · rw [if_pos h,card_erase_of_mem ((G.mem_neighborFinset ..).mpr h.symm),card_neighborFinset_eq_degree]
      · rw [if_neg h,erase_eq_of_notMem (fun hm => h ((G.mem_neighborFinset ..).mp hm).symm),
          card_neighborFinset_eq_degree,Nat.sub_zero]
    have near_mem (x : V) : x ∈ near b ↔ x ∈ A b ∧ G.Adj z x ∧ G.degree x = 3 := by
      simp [near,and_assoc]
    have subLow : near b ⊆ D := by
      intro x hx
      obtain ⟨ha,hg,hd⟩ := (near_mem x).mp hx
      exact mem_filter.mpr ⟨mem_univ _,different b ha,by rw [sizes x ha, if_pos hg, hd]⟩
    let O := A b \ near b
    have subHigh : O ⊆ U := by
      intro x hx
      obtain ⟨ha,hout⟩ := mem_sdiff.mp hx
      refine mem_filter.mpr ⟨mem_univ _, different b ha, ?_⟩
      rw [sizes x ha]
      have base := minimum x
      by_cases g : G.Adj z x
      · have nd : G.degree x ≠ 3 := fun h => hout ((near_mem x).mpr ⟨ha,g,h⟩)
        rw [if_pos g]; omega
      · simpa [g] using base
    have splitSize : O.card + (near b).card = (A b).card :=
      card_sdiff_add_card_eq_card (fun x hx => ((near_mem x).mp hx).1)
    have cap := Erdos64WeightedNeighbors.cut G bad small T (nonempty _)
    change 2 * U.card + D.card + 2 ≤ 2 * T.card at cap
    have same : (A b).card = T.card := equal b
    have highBound := card_le_card subHigh
    have lowBound := card_le_card subLow
    have nextHigh (h : 3 ≤ (G.neighborFinset z ∩ T).card) : O.card + 1 ≤ U.card := by
      have hz : z ∈ U := mem_filter.mpr ⟨mem_univ _,rootOutside _,h⟩
      have hn : z ∉ O := fun hp => rootOutside _ (mem_sdiff.mp hp).1
      simpa [card_insert_of_notMem hn] using card_le_card (insert_subset hz subHigh)
    have nextLow (h : (G.neighborFinset z ∩ T).card = 2) : (near b).card + 1 ≤ D.card := by
      have hz : z ∈ D := mem_filter.mpr ⟨mem_univ _,rootOutside _,h⟩
      have hn : z ∉ near b := fun hp => rootOutside _ ((near_mem z).mp hp).1
      simpa [card_insert_of_notMem hn] using card_le_card (insert_subset hz subLow)
    change 2 ≤ (near b).card ∧ (2 ≤ (G.neighborFinset z ∩ T).card → _) ∧
      (3 ≤ (G.neighborFinset z ∩ T).card → _)
    refine ⟨by omega, ?_, fun h => by have := nextHigh h; omega⟩
    intro h
    by_cases h3 : 3 ≤ (G.neighborFinset z ∩ T).card
    · have := nextHigh h3; omega
    · have := nextLow (by omega); omega
  have neighbors (b : Bool) : (near b).card ≤ (G.neighborFinset z ∩ A b).card := by
    rw [inter_comm]
    exact card_filter_le ..
  have three (b : Bool) := (lower b).2.1 ((lower (!b)).1.trans (neighbors (!b)))
  exact ⟨equal false, fun b => (lower b).2.2 ((three (!b)).trans (neighbors (!b)))⟩

/-- A vertex whose deletion makes the graph bipartite has at least eight cubic neighbors. -/
theorem apex_cubic_neighbors {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) (bip : (G.induce {x | x ≠ z}).IsBipartite)
    (minimum : ∀ w, 3 ≤ G.degree w)
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) :
    8 ≤ ((G.neighborFinset z).filter (fun w => G.degree w = 3)).card := by
  classical
  let C : (G.induce {x | x ≠ z}).Coloring Bool := bip.toColoring (by simp)
  let N (b : Bool) := ((shore G z C b ∩ G.neighborFinset z).filter (fun w => G.degree w = 3))
  have lower (b : Bool) : 4 ≤ (N b).card := (apex_shores G z C minimum bad small).2 b
  have subset (b : Bool) : N b ⊆ (G.neighborFinset z).filter (fun w => G.degree w = 3) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
  have dis : Disjoint (N false) (N true) := by
    apply Finset.disjoint_left.mpr
    intro x h₀ h₁
    obtain ⟨u,hu,rfl⟩ := mem_map.mp (mem_inter.mp (mem_filter.mp h₀).1).1
    obtain ⟨v,hv,eq⟩ := mem_map.mp (mem_inter.mp (mem_filter.mp h₁).1).1
    have ident : v = u := Subtype.ext eq
    exact Bool.noConfusion (((mem_filter.mp hu).2).symm.trans (ident ▸ (mem_filter.mp hv).2))
  have total := card_le_card (union_subset (subset false) (subset true))
  rw [card_union_of_disjoint dis] at total
  have := lower false
  have := lower true
  omega

end Erdos64WeightedApex
