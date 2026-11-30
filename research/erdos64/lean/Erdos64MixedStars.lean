import Erdos64PackedProjection

/-! Cubic vertices without high neighbors can serve as additional projection
centers. The unused singly attached vertices still admit ordinary path packing. -/
namespace Erdos64HighTriples
open SimpleGraph Finset
open scoped Classical
universe u

/-- Each arm supplies the edge from its zero-high center to its high label.
The arm and the old edge suppliers are disjoint, including their incidences
with all projection centers and the remaining ordinary low vertices. -/
theorem mixed_star_projection {V H Z E A X : Type u}
    [Fintype V] [Fintype H] [Fintype Z] [Fintype E] [Fintype A] [Fintype X]
    (G : SimpleGraph V) (front : H ⊕ Z ↪ V) (back : E ⊕ A ↪ V) (low : X ↪ V)
    (apart : ∀ u v, front u ≠ back v) (fl : ∀ u x, front u ≠ low x)
    (bl : ∀ v x, back v ≠ low x) (less : Fintype.card (H ⊕ Z) < Fintype.card V)
    (old : E → Finset H) (two : ∀ e, (old e).card = 2)
    (oldAdj : ∀ e h, h ∈ old e → G.Adj (front (.inl h)) (back (.inl e)))
    (center : A → Z) (label : A → H)
    (star : ∀ a, G.Adj (front (.inr (center a))) (back (.inr a)) ∧
      G.Adj (front (.inl (label a))) (back (.inr a)))
    (anchor : X → H) (attached : ∀ x, G.Adj (front (.inl (anchor x))) (low x))
    (F : SimpleGraph X) [DecidableRel F.Adj] (lowAdj : ∀ a b, F.Adj a b → G.Adj (low a) (low b))
    (upper : ∀ x, F.degree x ≤ 2) (C : Finset X) (full : ∀ x ∈ C, F.degree x = 2)
    (absent : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G)
    (smaller : ∀ (W : Type u) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ K) :
    ∃ (p : ℕ) (W : Type u) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      C.card ≤ 5*p ∧ Fintype.card W = Fintype.card H + Fintype.card Z + p ∧
      Q.edgeFinset.card = Fintype.card E + Fintype.card A + 2*p ∧
      (∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ Q) ∧
      ∀ (Y : Type u) [Fintype Y] (K : SimpleGraph Y) [DecidableRel K.Adj], K ⊑ Q → K.minDegree ≤ 2 := by
  classical
  let hi : H ↪ H ⊕ Z := ⟨Sum.inl,Sum.inl_injective⟩
  let pair (v : E ⊕ A) : Finset (H ⊕ Z) := match v with
    | .inl e => (old e).map hi
    | .inr a => {Sum.inr (center a), Sum.inl (label a)}
  have size (v) : (pair v).card = 2 := by cases v <;> simp [pair,two]
  have edge (v u) (hu : u ∈ pair v) : G.Adj (front u) (back v) := by
    rcases v with e|a
    · obtain ⟨h,hh,rfl⟩ := mem_map.mp hu
      exact oldAdj e h hh
    · rcases mem_insert.mp hu with eq|eq
      · exact eq ▸ (star a).1
      · exact (mem_singleton.mp eq) ▸ (star a).2
  simpa only [Fintype.card_sum] using packed_projection G front back low apart fl bl less pair
    size edge (fun x => Sum.inl (anchor x)) attached F lowAdj upper C full absent smaller

/-- Deleting selected arms from the singly attached graph loses at most one
additional eligible center per arm. All the arms already belong to B. -/
theorem star_boundary {X : Type u} [Fintype X] [DecidableEq X]
    (F : SimpleGraph X) [DecidableRel F.Adj] (A B T : Finset X) (inside : A ⊆ B)
    (leaves : ∀ x ∈ A, F.degree x ≤ 1) (full : ∀ x, x ∉ B → x ∉ T → F.degree x = 2) :
    let S := (univ : Finset X) \ A
    let F' := F.induce (S : Set X)
    let C := (univ : Finset S).filter (fun x => F'.degree x = 2)
    Fintype.card X ≤ C.card + B.card + T.card + A.card := by
  classical
  intro S F' C
  let adj := A.biUnion (fun x => F.neighborFinset x)
  have cost : adj.card ≤ A.card := by
    calc
      adj.card ≤ ∑ v ∈ A, (F.neighborFinset v).card := card_biUnion_le
      _ ≤ ∑ _ ∈ A, 1 := sum_le_sum (fun v hv => by simpa using leaves v hv)
      _ = A.card := by simp
  let incl : S ↪ X := Function.Embedding.subtype _
  have cover : univ ⊆ C.map incl ∪ B ∪ T ∪ adj := by
    intro x _
    by_cases hb : x ∈ B
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hb))
    by_cases ht : x ∈ T
    · exact mem_union_left _ (mem_union_right _ ht)
    by_cases ha : x ∈ adj
    · exact mem_union_right _ ha
    apply mem_union_left
    apply mem_union_left
    apply mem_union_left
    have xin : x ∈ S := mem_sdiff.mpr ⟨mem_univ _,fun h => hb (inside h)⟩
    let v : S := ⟨x,xin⟩
    have subset : F.neighborFinset x ⊆ S := by
      intro y hy
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,fun h => ha (mem_biUnion.mpr ⟨y,h,?_⟩)⟩
      exact (F.mem_neighborFinset ..).mpr ((F.mem_neighborFinset ..).mp hy).symm
    have eq := congrArg Finset.card (F.map_neighborFinset_induce (s := (S : Set X)) v)
    rw [card_map,card_neighborFinset_eq_degree,Finset.toFinset_coe] at eq
    have reduced : F'.degree v = (F.neighborFinset x ∩ S).card :=
      (congrArg (@SimpleGraph.degree _ F' v) (Subsingleton.elim _ _)).trans eq
    rw [Finset.inter_eq_left.mpr subset,card_neighborFinset_eq_degree] at reduced
    exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,reduced.trans (full x hb ht)⟩,rfl⟩
  have bound := card_le_card cover
  rw [card_univ] at bound
  have h₁ := card_union_le (C.map incl) B
  have h₂ := card_union_le (C.map incl ∪ B) T
  have h₃ := card_union_le (C.map incl ∪ B ∪ T) adj
  rw [card_map] at h₁
  omega

/-- s centers have two arms and t centers have three. Each three-arm center
decreases the projected deficit by one. The two core-boundary counts are b,
the number of distinct singly attached neighbors of zero-high vertices, and g,
the number of two-high suppliers whose remaining edge goes to a zero-high vertex. -/
theorem mixed_star_order {n h e d z l p s t b g m : ℕ}
    (partition : n=h+e+z+l) (deficit : d+e=2*h)
    (windows : l+g ≤ 5*p+b+e+2*s+3*t) (cap : h+s+t+p ≤ m) :
    n+2*d+g+3*s+2*t ≤ 5*m+z+b := by omega

/-- With one promoted degree-three center the five checked low-deficit
cutoffs already exclude each of the three boundary profiles below. -/
theorem cubical_star_at_budget_eight {d z n m b g : ℕ}
    (budget : d+z=8) (range : 5 ≤ d ∧ d ≤ 7) (neighbors : b ≤ 3*z)
    (size : n+2*d+g+2 ≤ 5*m+z+b)
    (caps : (d=5 → m≤5) ∧ (d=6 → m≤8) ∧ (d=7 → m≤10)) :
    n ≤ 38 := by omega

/-- When there are two zero-high vertices and no three-arm star, b and g
also record the loss of the available two-high boundary edges. -/
theorem two_zeros_bound {n b g s : ℕ}
    (size : n+12+g+3*s ≤ 52+b)
    (branches : (b ≤ 2 ∧ 2 ≤ g) ∨ (b ≤ 3 ∧ 1 ≤ s) ∨ (b ≤ 4 ∧ 2 ≤ s)) :
    n ≤ 40 := by omega

end Erdos64HighTriples
