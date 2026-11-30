import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Fintype.Sum
import Erdos64Parity

namespace Erdos64Bipartition

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

/-- The vertices of the first color. -/
abbrev Left (C : G.Coloring Bool) := {v : V // C v = false}

/-- The vertices of the other color. -/
abbrev Right (C : G.Coloring Bool) := {v : V // C v ≠ false}

/-- The original adjacency relation restricted to opposite colors. -/
abbrev relation (C : G.Coloring Bool) (l : Left C) (r : Right C) := G.Adj l.val r.val

instance (C : G.Coloring Bool) [DecidableRel G.Adj] : DecidableRel (relation C) :=
  fun l r => inferInstanceAs (Decidable (G.Adj l.val r.val))

private theorem eq_of_right_colors (C : G.Coloring Bool) (r s : Right C) : C r.val = C s.val :=
  (Bool.eq_true_of_not_eq_false r.prop).trans (Bool.eq_true_of_not_eq_false s.prop).symm

/-- On a proper two-coloring, the two incidence sides recover the original graph. -/
def incidenceIso (C : G.Coloring Bool) : Erdos64Parity.incidenceGraph (relation C) ≃g G where
  toEquiv := Equiv.sumCompl (fun v : V => C v = false)
  map_rel_iff' := by
    rintro (l | r) (l' | r')
    · change G.Adj l.val l'.val ↔ False
      exact iff_false_intro (fun h => C.valid h (l.prop.trans l'.prop.symm))
    · rfl
    · exact G.adj_comm _ _
    · change G.Adj r.val r'.val ↔ False
      exact iff_false_intro (fun h => C.valid h (eq_of_right_colors C r r'))

/-- Cubic bipartite incidence data on the color classes, including the vertex count and isomorphism. -/
structure CubicBipartition (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] where
  coloring : G.Coloring Bool
  nonemptyRight : Nonempty (Right coloring)
  cardEq : Fintype.card (Left coloring) = Fintype.card (Right coloring)
  cardVertices : Fintype.card V = 2 * Fintype.card (Left coloring)
  leftDegree : ∀ l, ((univ : Finset (Right coloring)).filter (relation coloring l)).card = 3
  rightDegree : ∀ r, ((univ : Finset (Left coloring)).filter (fun l => relation coloring l r)).card = 3
  iso : Erdos64Parity.incidenceGraph (relation coloring) ≃g G

private theorem card_filter_eq_degree [Fintype V] [DecidableRel G.Adj] (v : V)
    (p : V → Prop) [DecidablePred p] (h : ∀ w, G.Adj v w → p w) :
    ((univ : Finset {w : V // p w}).filter (fun w => G.Adj v w.val)).card = G.degree v := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
  · intro w hw
    exact (G.mem_neighborFinset v _).mpr (Finset.mem_filter.mp hw).2
  · intro w hw
    have hw' := (G.mem_neighborFinset v _).mp hw
    exact ⟨⟨w, h w hw'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩, rfl⟩

/-- A nonempty finite cubic bipartite graph gives balanced incidence data with degree three. -/
theorem exists_cubicBipartition [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hb : G.IsBipartite) (hc : G.IsRegularOfDegree 3) : Nonempty (CubicBipartition G) := by
  let C : G.Coloring Bool := hb.toColoring (by simp)
  have hleft (l : Left C) : ((univ : Finset (Right C)).filter (relation C l)).card = 3 := by
    refine (card_filter_eq_degree l.val (fun w => C w ≠ false) ?_).trans (hc l.val)
    intro w hw he
    exact C.valid hw (l.prop.trans he.symm)
  have hright (r : Right C) : ((univ : Finset (Left C)).filter (fun l => relation C l r)).card = 3 := by
    have heq : (univ : Finset (Left C)).filter (fun l => relation C l r) =
        univ.filter (fun l => G.Adj r.val l.val) := by
      ext l
      simp only [mem_filter, mem_univ, true_and]
      exact G.adj_comm l.val r.val
    rw [heq]
    refine (card_filter_eq_degree r.val (fun w => C w = false) ?_).trans (hc r.val)
    intro w hw
    by_contra he
    exact C.valid hw (eq_of_right_colors C r ⟨w, he⟩)
  have hcard := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (relation C)
    (s := (univ : Finset (Left C))) (t := (univ : Finset (Right C)))
  have hcard' : Fintype.card (Left C) * 3 = Fintype.card (Right C) * 3 := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, hleft, hright] using hcard
  have heq : Fintype.card (Left C) = Fintype.card (Right C) := by omega
  have hv : Fintype.card (Left C) + Fintype.card (Right C) = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (incidenceIso C).toEquiv
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hR : Nonempty (Right C) := Fintype.card_pos_iff.mp (by omega)
  exact ⟨⟨C, hR, heq, by omega, hleft, hright, incidenceIso C⟩⟩

end Erdos64Bipartition
