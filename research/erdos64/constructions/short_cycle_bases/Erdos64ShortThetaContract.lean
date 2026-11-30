import Erdos64ShortTheta

/-! The forced (K_{2,3}) assignment realizes the symmetric seven-cell,
with its three ports at the singleton tips. -/
namespace Erdos64ShortTheta

open SimpleGraph Erdos64CellTemplates Erdos64ConcreteExpansion

variable {I V : Type*} {B : SimpleGraph I} {G : SimpleGraph V}

/-- The three degree-two vertices of the labelled (K_{2,3}). -/
def tip (j : Fin 3) : Fin 5 := ⟨j.val + 2, by omega⟩

private theorem tip_injective : Function.Injective tip := by
  decide +kernel

private def tags : Node (2 : Kind) → Fin 5 × Fin 3 :=
  ![(0,0),(0,1),(0,2),(2,0),(3,0),(4,0),(1,0)]

private theorem tags_injective : Function.Injective tags := by
  decide +kernel

private theorem singleton_fiber :
    ∀ x y : Node (2 : Kind), (tags x).1 ≠ 0 → (tags x).1 = (tags y).1 → x = y := by
  decide +kernel

private theorem singleton_port : ∀ a b : Fin 3, port (0 : Kind) a = port (0 : Kind) b := by
  decide +kernel

private theorem triangle_ports : Function.Injective (port (1 : Kind)) := by
  decide +kernel

private theorem triangle_edge :
    ∀ a b : Fin 3, a ≠ b → (graph (1 : Kind)).Adj (port (1 : Kind) a) (port (1 : Kind) b) := by
  decide +kernel

private def mergedEdges : Edges 7 :=
  [(0,1),(0,2),(1,2),(0,3),(1,4),(2,5),(3,6),(4,6),(5,6)]

private theorem edge_choices :
    ∀ i j : Fin 7, (i,j) ∈ mergedEdges →
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨
      (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 5) ∨
      (i = 3 ∧ j = 6) ∨ (i = 4 ∧ j = 6) ∨ (i = 5 ∧ j = 6) := by
  decide +kernel

private theorem template_edges (i j : Node (2 : Kind)) (adj : (graph (2 : Kind)).Adj i j) :
    EdgeIn mergedEdges i j := by
  have forward : ∀ a b : Fin 7, (a.val,b.val) ∈ edgeLists[2]! → (a,b) ∈ mergedEdges := by
    decide +kernel
  rw [graph, SimpleGraph.fromRel_adj] at adj
  exact adj.2.imp (forward i j) (forward j i)

private theorem merge_triangle_first (e : Expansion B G) (v : Fin 5 ↪ I)
    (h : Realizes B v k23)
    (triangle : e.kind (v 0) = 1) (branch : e.kind (v 1) = 0)
    (tipKind : ∀ j : Fin 3, e.kind (v (tip j)) = 0) :
    ∃ φ : graph (2 : Kind) →g G, Function.Injective φ ∧ ∀ (j a : Fin 3),
      φ (port (2 : Kind) j) = e.cell (v (tip j)) (port (e.kind (v (tip j))) a) := by
  let placed (i : Fin 5) (a : Fin 3) := e.cell (v i) (port (e.kind (v i)) a)
  have on_singleton (i : Fin 5) (hi : e.kind (v i) = 0) (a : Fin 3) :
      placed i a = placed i 0 := by
    apply congrArg (e.cell (v i))
    rw [hi]
    exact singleton_port a 0
  have ea (j : Fin 3) : EdgeIn k23 0 (tip j) :=
    (show ∀ j : Fin 3, EdgeIn k23 0 (tip j) by decide) j
  have eb (j : Fin 3) : EdgeIn k23 (tip j) 1 :=
    (show ∀ j : Fin 3, EdgeIn k23 (tip j) 1 by decide) j
  let leftPort (j : Fin 3) := e.ports (v 0) ⟨v (tip j), h (ea j)⟩
  have port_inj : Function.Injective leftPort := by
    intro i j eq
    exact tip_injective (v.injective (congrArg Subtype.val ((e.ports _).injective eq)))
  let f (i : Node (2 : Kind)) : V :=
    placed (tags i).1 (if (tags i).1 = 0 then leftPort (tags i).2 else 0)
  have same_cell (i : Node (2 : Kind)) :
      f i ∈ Set.range (e.cell (v (tags i).1)) := ⟨_, rfl⟩
  have f_inj : Function.Injective f := by
    intro i j eq
    have owner : (tags i).1 = (tags j).1 := by
      by_contra ne
      exact Set.disjoint_left.mp (e.disjoint (v.injective.ne ne)) (same_cell i) (eq ▸ same_cell j)
    by_cases first : (tags i).1 = 0
    · have second : (tags j).1 = 0 := owner.symm.trans first
      simp only [f, first, second] at eq
      have portNodes := e.inj (v 0) eq
      rw [triangle] at portNodes
      apply tags_injective
      exact Prod.ext owner (port_inj (triangle_ports portNodes))
    · exact singleton_fiber i j first owner
  have left_edges (i j : Fin 3) (ne : i ≠ j) :
      G.Adj (placed 0 (leftPort i)) (placed 0 (leftPort j)) := by
    apply (e.cell (v 0)).map_adj
    rw [triangle]
    exact triangle_edge _ _ (port_inj.ne ne)
  have left_join (j : Fin 3) : G.Adj (placed 0 (leftPort j)) (placed (tip j) 0) := by
    have adj : B.Adj (v 0) (v (tip j)) := h (ea j)
    have link := e.link (v 0) (v (tip j)) adj
    change G.Adj (placed 0 (leftPort j)) (placed (tip j) (e.ports _ ⟨_, adj.symm⟩)) at link
    rwa [on_singleton _ (tipKind j)] at link
  have right_join (j : Fin 3) : G.Adj (placed (tip j) 0) (placed 1 0) := by
    have adj : B.Adj (v (tip j)) (v 1) := h (eb j)
    have link := e.link (v (tip j)) (v 1) adj
    change G.Adj (placed (tip j) (e.ports _ ⟨_, adj⟩)) (placed 1 (e.ports _ ⟨_, adj.symm⟩)) at link
    rwa [on_singleton _ (tipKind j), on_singleton _ branch] at link
  have listed {i j : Node (2 : Kind)} (edge : (i,j) ∈ mergedEdges) : G.Adj (f i) (f j) := by
    rcases edge_choices i j edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact left_edges 0 1 (by decide)
    · exact left_edges 0 2 (by decide)
    · exact left_edges 1 2 (by decide)
    · exact left_join 0
    · exact left_join 1
    · exact left_join 2
    · exact right_join 0
    · exact right_join 1
    · exact right_join 2
  refine ⟨⟨f, ?_⟩, f_inj, ?_⟩
  · intro i j adj
    rcases template_edges i j adj with forward | backward
    · exact listed forward
    · exact (listed backward).symm
  · intro j a
    have at_port : f (port (2 : Kind) j) = placed (tip j) 0 := by
      fin_cases j <;> rfl
    exact at_port.trans (on_singleton _ (tipKind j) a).symm

/-- The five placed cells on a (K_{2,3}) in an avoiding expansion contain a
copy of the symmetric order-seven library cell, with its ports at the tips. -/
theorem k23_merged_cell (e : Expansion B G) (avoid : ¬ HasForbidden G)
    (v : Fin 5 ↪ I) (h : Realizes B v k23) :
    ∃ φ : graph (2 : Kind) →g G, Function.Injective φ ∧ ∀ (j a : Fin 3),
      φ (port (2 : Kind) j) = e.cell (v (tip j)) (port (e.kind (v (tip j))) a) := by
  obtain ⟨ways, t2, t3, t4⟩ := k23_unique_pattern e avoid v h
  have tipKind (j : Fin 3) : e.kind (v (tip j)) = 0 := by
    fin_cases j
    · exact t2
    · exact t3
    · exact t4
  rcases ways with ⟨a,b⟩ | ⟨a,b⟩
  · exact merge_triangle_first e v h a b tipKind
  · let w := branchSwap.toEmbedding.trans v
    have same : ∀ j : Fin 3, branchSwap (tip j) = tip j := by decide +kernel
    have wtip (j : Fin 3) : w (tip j) = v (tip j) := congrArg v (same j)
    obtain ⟨φ, inj, ports⟩ :=
      merge_triangle_first e w (swap_realizes h) b a (fun j => wtip j ▸ tipKind j)
    exact ⟨φ, inj, fun j a => wtip j ▸ ports j a⟩

#print axioms k23_merged_cell

end Erdos64ShortTheta
