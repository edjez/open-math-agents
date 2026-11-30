import Erdos64WeightedApex

/-! The deletion of a bipartizing vertex from a minimum-order counterexample is
connected and has a perfect matching. -/

namespace Erdos64WeightedApex
open Finset SimpleGraph
open scoped Classical
universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Deleting a vertex of degree at least five preserves connectedness in a minimum-order
counterexample. This assertion holds even when the deletion is not bipartite. -/
theorem connected_delete_of_five (z : V) (large : 5 ≤ G.degree z)
    (minimum : ∀ x, 3 ≤ G.degree x)
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) :
    (G.induce {x | x ≠ z}).Connected := by
  classical
  let H := G.induce {x | x ≠ z}
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.neighborFinset z).card by
    rw [card_neighborFinset_eq_degree]; omega)
  rw [SimpleGraph.connected_iff]
  refine ⟨?_,⟨⟨x,((G.mem_neighborFinset ..).mp hx).ne.symm⟩⟩⟩
  intro u v
  by_contra noPath
  let c (w : V) := if h : w = z then false else decide (H.Reachable u ⟨w,h⟩)
  have uz : u.val ≠ z := u.prop
  have vz : v.val ≠ z := v.prop
  have cu : c u.val = true := by simp [c,uz,Reachable.rfl]
  have cv : c v.val = false := by simpa [c,vz] using noPath
  have const {x y : V} (xn : x ≠ z) (yn : y ≠ z) (edge : G.Adj x y) : c x = c y := by
    have e : H.Adj ⟨x,xn⟩ ⟨y,yn⟩ := edge
    have h : H.Reachable u ⟨x,xn⟩ ↔ H.Reachable u ⟨y,yn⟩ :=
      ⟨fun p => p.trans e.reachable, fun p => p.trans e.symm.reachable⟩
    simp [c,xn,yn,h]
  let N (b : Bool) := (G.neighborFinset z).filter (fun w => c w = b)
  have bound (b : Bool) : (N b).card ≤ 2 := by
    by_contra! many
    let U : Set V := {w | w = z ∨ c w = b}
    let Z : U := ⟨z,Or.inl rfl⟩
    have excluded : ∃ w, w ∉ U := by
      cases b
      · exact ⟨u.val,fun h => h.elim u.prop (fun q => Bool.noConfusion (cu.symm.trans q))⟩
      · exact ⟨v.val,fun h => h.elim v.prop (fun q => Bool.noConfusion (cv.symm.trans q))⟩
    obtain ⟨outside,hout⟩ := excluded
    have less : Fintype.card U < Fintype.card V := Fintype.card_subtype_lt hout
    have rd : 3 ≤ (G.induce U).degree Z := by
      have sub : N b ⊆ G.neighborFinset z ∩ U.toFinset := by
        intro y hy
        obtain ⟨adj,hc⟩ := mem_filter.mp hy
        exact mem_inter.mpr ⟨adj,Set.mem_toFinset.mpr (Or.inr hc)⟩
      have hs := card_le_card sub
      have eq := congrArg Finset.card (G.map_neighborFinset_induce (s := U) Z)
      rw [card_map,card_neighborFinset_eq_degree] at eq
      exact (show 3 ≤ (N b).card from many).trans (hs.trans eq.ge)
    have all (w : U) : 3 ≤ (G.induce U).degree w := by
      by_cases wz : w.val = z
      · exact (show w = Z from Subtype.ext wz) ▸ rd
      have keep : G.neighborSet w.val ⊆ U := by
        intro y edge
        by_cases yz : y = z
        · exact Or.inl yz
        · exact Or.inr ((const wz yz edge).symm.trans (w.prop.resolve_left wz))
      rw [degree_induce_of_neighborSet_subset keep]
      exact minimum w.val
    have : Nonempty U := ⟨Z⟩
    obtain ⟨k,hk,cy⟩ := small U (G.induce U) less ((G.induce U).le_minDegree_of_forall_le_degree 3 all)
    exact bad ⟨k,hk,cy.trans (SimpleGraph.Embedding.induce U).isContained⟩
  have sep : Disjoint (N true) (N false) := Finset.disjoint_left.mpr (fun w hw hw' =>
    Bool.noConfusion (((mem_filter.mp hw).2).symm.trans (mem_filter.mp hw').2))
  have unite : N true ∪ N false = G.neighborFinset z := by
    ext w
    cases h : c w <;> simp [N,h]
  have eq := congrArg Finset.card unite
  rw [card_union_of_disjoint sep,card_neighborFinset_eq_degree] at eq
  have := bound false
  have := bound true
  omega

/-- The graph remaining after deleting a bipartizing vertex has a perfect matching. -/
theorem apex_perfect_matching (z : V) (bip : (G.induce {x | x ≠ z}).IsBipartite)
    (minimum : ∀ x, 3 ≤ G.degree x)
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) :
    ∃ M : (G.induce {x | x ≠ z}).Subgraph, M.IsPerfectMatching := by
  classical
  let Y := {x : V // x ≠ z}
  let H := G.induce {x | x ≠ z}
  let C : H.Coloring Bool := bip.toColoring (by simp)
  let val : Y ↪ V := Function.Embedding.subtype _
  let N (s : Finset Y) := s.biUnion (fun w => H.neighborFinset w)
  have mono (b : Bool) (s : Finset Y) (same : ∀ w ∈ s, C w = b) : s.card ≤ (N s).card := by
    let T := insert z ((N s).map val)
    let U := univ.filter (fun v => v ∉ T ∧ 3 ≤ (G.neighborFinset v ∩ T).card)
    have sub : s.map val ⊆ U := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
      have out : val x ∉ T := by
        intro ht
        rcases mem_insert.mp ht with hz | hn
        · exact x.prop hz
        · obtain ⟨y,hy,e⟩ := mem_map.mp hn
          have eq := val.injective e
          obtain ⟨q,hq,edge⟩ := mem_biUnion.mp hy
          exact C.valid ((H.mem_neighborFinset ..).mp edge) ((same q hq).trans (eq ▸ (same x hx).symm))
      have all : G.neighborFinset (val x) ⊆ T := by
        intro y hy
        by_cases h : y = z
        · exact h ▸ mem_insert_self ..
        let a : Y := ⟨y,h⟩
        have adjacent : H.Adj x a := (G.mem_neighborFinset ..).mp hy
        exact mem_insert_of_mem (mem_map.mpr ⟨a,mem_biUnion.mpr ⟨x,hx,(H.mem_neighborFinset ..).mpr adjacent⟩,rfl⟩)
      exact mem_filter.mpr ⟨mem_univ _, out, by rw [inter_eq_left.mpr all,card_neighborFinset_eq_degree]; exact minimum _⟩
    have cap := Erdos64WeightedNeighbors.cut G bad small T (insert_nonempty ..)
    change 2 * U.card + _ + 2 ≤ 2 * T.card at cap
    have hs := card_le_card sub
    rw [card_map] at hs
    have ht : T.card ≤ (N s).card + 1 := by simpa only [T,card_map] using card_insert_le z ((N s).map val)
    omega
  have all (s : Finset Y) : s.card ≤ (N s).card := by
    let A (b : Bool) := s.filter (fun x => C x = b)
    have sumA : (A true).card + (A false).card = s.card := by
      have dis : Disjoint (A true) (A false) := Finset.disjoint_left.mpr (fun _ ht hf =>
        Bool.noConfusion (((mem_filter.mp ht).2).symm.trans (mem_filter.mp hf).2))
      have eq : A true ∪ A false = s := by ext x; cases h : C x <;> simp [A,h]
      exact (card_union_of_disjoint dis).symm.trans (congrArg Finset.card eq)
    have sep : Disjoint (N (A true)) (N (A false)) := by
      apply Finset.disjoint_left.mpr
      intro w h₀ h₁
      obtain ⟨x,hx,ex⟩ := mem_biUnion.mp h₀
      obtain ⟨y,hy,ey⟩ := mem_biUnion.mp h₁
      have h := C.valid ((H.mem_neighborFinset ..).mp ex)
      have h' := C.valid ((H.mem_neighborFinset ..).mp ey)
      rw [(mem_filter.mp hx).2] at h
      rw [(mem_filter.mp hy).2] at h'
      cases q : C w
      · exact h' q.symm
      · exact h q.symm
    have subset (b : Bool) : N (A b) ⊆ N s := by
      intro w hw
      obtain ⟨x,hx,h⟩ := mem_biUnion.mp hw
      exact mem_biUnion.mpr ⟨x,(mem_filter.mp hx).1,h⟩
    have hs := card_le_card (union_subset (subset true) (subset false))
    rw [card_union_of_disjoint sep] at hs
    have h (b : Bool) := mono b (A b) (fun _ hx => (mem_filter.mp hx).2)
    exact sumA ▸ ((Nat.add_le_add (h true) (h false)).trans hs)
  obtain ⟨P,Q,parts⟩ := bip.exists_isBipartiteWith
  apply SimpleGraph.exists_isPerfectMatching_of_forall_ncard_le parts
  intro s
  have hs := all s.toFinset
  change s.ncard ≤ (⋃ x : Y, ⋃ _ : x ∈ s, H.neighborSet x).ncard
  simpa [N, ← Set.ncard_coe_finset, neighborFinset_def] using hs

/-- Deleting a bipartizing vertex in a minimum-order counterexample leaves a
connected graph with a perfect matching. -/
theorem apex_connected_matching (z : V) (bip : (G.induce {x | x ≠ z}).IsBipartite)
    (minimum : ∀ x, 3 ≤ G.degree x)
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) :
    (G.induce {x | x ≠ z}).Connected ∧ ∃ M : (G.induce {x | x ≠ z}).Subgraph, M.IsPerfectMatching := by
  have lower := apex_cubic_neighbors G z bip minimum bad small
  have d := (card_filter_le (G.neighborFinset z) (fun w => G.degree w = 3)).trans (G.card_neighborFinset_eq_degree z).le
  exact ⟨connected_delete_of_five G z (by omega) minimum bad small,
    apex_perfect_matching G z bip minimum bad small⟩

end Erdos64WeightedApex
