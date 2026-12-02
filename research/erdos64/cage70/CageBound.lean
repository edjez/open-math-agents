import IncidenceBridge
import Order64

namespace Cage70
open SimpleGraph Finset

/-- Every nonempty cubic bipartite graph avoiding squares, hexagons and
octagons has at least 66 vertices. The order-64 exclusion is new here. -/
theorem order_ge_66 {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (s : V → Bool) (proper : ∀ {a b}, G.Adj a b → s a ≠ s b)
    (cubic : ∀ x, (G.neighborSet x).ncard = 3)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no6 : ¬ cycleGraph 6 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) :
    66 ≤ Fintype.card V := by
  classical
  obtain ⟨n,order,e,R,edge,rows,cols⟩ := Prior.incidence_numbering G s proper cubic
  have pos : 0 < Fintype.card V := Fintype.card_pos
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let p := (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n).trans e.toEmbedding
  let l := (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n).trans e.toEmbedding
  have apart (x y : Fin n) : p x ≠ l y := by
    intro h
    have bad : (Sum.inl x : Fin n ⊕ Fin n) = Sum.inr y := e.injective h
    cases bad
  obtain ⟨pair,square,size⟩ := Prior.point_graph_constraints G cubic p l apart R
    (fun x y h => (edge x y).mp h) rows cols no4 no6 no8
  simp only [Fintype.card_fin] at size
  by_contra! low
  have eq : n = 32 := by omega
  subst n
  exact no_32_incidence R rows cols pair square

#print axioms order_ge_66
end Cage70
