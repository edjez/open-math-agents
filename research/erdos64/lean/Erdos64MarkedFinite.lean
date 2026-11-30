import Erdos64SmallFiniteCertificate
import Erdos64MarkedBounds
import Erdos64SmallDefectIndependent

namespace Erdos64MarkedBounds
open SimpleGraph

/-- The unconditional two-mark theorem permits arbitrary colors for the marked vertices. -/
theorem marked65 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (c : G.Coloring Bool) (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v) (size : Fintype.card V ≤ 65) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  exact marked_of_near G s t c ds dt ordinary 21 (by omega)
    (fun W _ H _ z hW low away => Erdos64SmallFiniteCertificate.markedDegree H z hW low away)

end Erdos64MarkedBounds

namespace Erdos64SmallDefectIndependent
open SimpleGraph

/-- Even-order graphs through 64 with a bipartizing vertex. -/
theorem certified_even_apex {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (bip : (G.induce {v | v ≠ z}).IsBipartite) (even : Even (Fintype.card V))
    (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 65) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  of_even_apex G z bip even minimum size Erdos64SmallFiniteCertificate.finite

/-- Through 64 vertices a bipartizing vertex with at most seven cubic neighbors suffices. -/
theorem certified_seven_cubic_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (bip : (G.induce {v | v ≠ z}).IsBipartite)
    (few : ((G.neighborFinset z).filter (fun x => G.degree x = 3)).card ≤ 7)
    (minimum : ∀ v, 3 ≤ G.degree v) (size : Fintype.card V ≤ 64) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G :=
  of_seven_cubic_neighbors G z bip few minimum size Erdos64SmallFiniteCertificate.finite

end Erdos64SmallDefectIndependent
