import Erdos64Expansion

/-!
# Odd-cycle transversals in a minimum cubic counterexample

The independent-set expansion forces every independent set to miss at least
two vertices from half the order. After deleting vertices to make the graph
bipartite, its two independent color classes must both respect that bound.
-/

namespace Erdos64OddTransversal

open SimpleGraph Finset
open scoped Classical
universe u

variable {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (bad : ¬∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → Nonempty W → (∀ w, Q.degree w = 3) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q)

include cubic in
omit [Nonempty V] [DecidableEq V] in
private theorem even_order : Even (Fintype.card V) := by
  simpa [cubic, show Odd 3 by decide] using G.even_card_odd_degree_vertices

include cubic bad in
omit [DecidableEq V] in
private theorem six_le_order : 6 ≤ Fintype.card V := by
  classical
  by_contra! short
  have lower := G.degree_lt_card_verts (Classical.arbitrary V)
  rw [cubic] at lower
  obtain ⟨t, ht⟩ := even_order G cubic
  have four : Fintype.card V = 4 := by omega
  let e : Fin 4 ≃ V := Fintype.equivOfCardEq (by simp [four])
  have full (x : V) : G.IsUniversal x := (G.degree_eq_card_sub_one x).mp (by rw [cubic, four])
  apply bad
  refine ⟨2, by decide, ⟨⟨⟨e, ?_⟩, e.injective⟩⟩⟩
  intro i j edge
  exact full _ (fun h => edge.ne (e.injective h))

include cubic bad small

/-- The independence number in a minimum cubic counterexample is at most half the order minus two. -/
theorem independent_card_bound (I : Finset V) (indep : G.IsIndepSet (I : Set V)) :
    2 * I.card + 4 ≤ Fintype.card V := by
  classical
  by_contra! large
  obtain ⟨t, ht⟩ := even_order G cubic
  have six := six_le_order G cubic bad
  obtain ⟨S, subset, size⟩ := exists_subset_card_eq (s := I) (n := t-1) (by omega)
  have ind : G.IsIndepSet (S : Set V) := fun _ hx _ hy diff => indep (subset hx) (subset hy) diff
  have expands := Erdos64Expansion.independent_expansion_of_smaller_cubic G cubic bad small S ind
    (by omega) (by omega)
  have outside : S.biUnion (fun v => G.neighborFinset v) ⊆ Sᶜ := by
    intro x hx
    obtain ⟨v, hv, adj⟩ := mem_biUnion.mp hx
    have edge := (G.mem_neighborFinset _ _).mp adj
    exact mem_compl.mpr (fun inside => ind hv inside edge.ne edge)
  have upper := card_le_card outside
  rw [card_compl] at upper
  omega

/-- At least four vertex deletions are required to make a minimum cubic counterexample bipartite. -/
theorem vertex_deletion_bound (D : Finset V) (hb : (G.induce (D : Set V)ᶜ).IsBipartite) :
    4 ≤ D.card := by
  classical
  let U := ↥(D : Set V)ᶜ
  let C : (G.induce (D : Set V)ᶜ).Coloring (Fin 2) := hb.some
  let cls (i : Fin 2) := (univ : Finset U).filter (fun x => C x = i)
  let incl : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have bound (i : Fin 2) : 2 * (cls i).card + 4 ≤ Fintype.card V := by
    have indep : G.IsIndepSet (((cls i).map incl : Finset V) : Set V) := by
      intro x hx y hy _ edge
      obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
      exact C.valid (show (G.induce (D : Set V)ᶜ).Adj x' y' from edge)
        ((mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm)
    simpa using independent_card_bound G cubic bad small ((cls i).map incl) indep
  have total : (cls 0).card + (cls 1).card = Fintype.card U := by
    have partition := sum_card_fiberwise_eq_card_filter (univ : Finset U) (univ : Finset (Fin 2)) C
    simpa only [Fin.sum_univ_two, mem_univ, filter_true, card_univ, cls] using partition
  have rest : Fintype.card U = Fintype.card V - D.card := by
    change Fintype.card {v : V // v ∈ (D : Set V)ᶜ} = _
    rw [Fintype.card_subtype]
    have eq : univ.filter (fun v : V => v ∈ (D : Set V)ᶜ) = Dᶜ := by ext; simp
    rw [eq, card_compl]
  have b0 := bound 0
  have b1 := bound 1
  have six := six_le_order G cubic bad
  omega

/-- At least four edge deletions are required to make a minimum cubic counterexample bipartite. -/
theorem edge_deletion_bound (E : Finset (Sym2 V)) (hb : (G.deleteEdges (E : Set (Sym2 V))).IsBipartite) :
    4 ≤ E.card := by
  classical
  let D := E.image (fun e => e.out.1)
  have good : (G.induce (D : Set V)ᶜ).IsBipartite := by
    apply Colorable.of_hom (G' := G.deleteEdges (E : Set (Sym2 V))) _ hb
    refine ⟨Subtype.val, ?_⟩
    intro x y adj
    apply deleteEdges_adj.mpr
    refine ⟨adj, ?_⟩
    intro deleted
    have inD : s(x.val,y.val).out.1 ∈ D := mem_image_of_mem _ deleted
    rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s(x.val,y.val)) with hx | hy
    · exact x.prop (hx ▸ inD)
    · exact y.prop (hy ▸ inD)
  exact (vertex_deletion_bound G cubic bad small D good).trans card_image_le

end Erdos64OddTransversal
