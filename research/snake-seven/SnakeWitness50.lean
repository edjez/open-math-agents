import SnakeFaces
import OneAxis

/-! A concrete 50-edge induced path obtained by joining two six-cube snakes from
the independent one-axis search. No native decision procedures enter the proof. -/
namespace SnakeWitness50

open SimpleGraph SnakeInBox SevenSnake SnakeFaces

def labels : List Packed :=
  [25, 17, 19, 23, 22, 54, 38, 39, 35, 33, 41, 40, 44, 60, 61, 63, 59, 58, 26, 10, 11, 15, 13, 5, 4, 0, 64, 65, 67, 71, 70, 78, 94, 95, 93, 85, 84, 116, 100, 101, 109, 111, 107, 106, 98, 114, 115, 113, 121, 120, 88]

def vertices : List Vtx := labels.map unpack

local instance (a b : Vtx) : Decidable ((Hypercube 7).Adj a b) :=
  decidable_of_iff _ (cube_adj _ _).symm

theorem nonempty : vertices ≠ [] := by decide +kernel
theorem chain : vertices.IsChain (Hypercube 7).Adj := by decide +kernel
theorem distinct : vertices.Nodup := by decide +kernel

theorem chordless : ∀ i j : Fin vertices.length,
    (Hypercube 7).Adj (vertices.get i) (vertices.get j) →
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by decide +kernel

def walk : (Hypercube 7).Walk (vertices.head nonempty) (vertices.getLast nonempty) :=
  Walk.ofSupport vertices nonempty chain

theorem support : walk.support = vertices := Walk.support_ofSupport nonempty chain

theorem length : walk.length = 50 := by
  rw [walk,Walk.length_ofSupport]
  decide +kernel

theorem isPath : walk.IsPath := by
  rw [Walk.isPath_def,support]
  exact distinct

theorem induced : walk.toSubgraph.IsInduced := by
  intro x hx y hy edge
  obtain ⟨i,ix,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (walk.mem_verts_toSubgraph.mp hx)
  obtain ⟨j,jy,hj⟩ := Walk.mem_support_iff_exists_getVert.mp (walk.mem_verts_toSubgraph.mp hy)
  have position (k : Nat) (hk : k ≤ walk.length) :
      ∃ hk' : k < vertices.length, vertices.get ⟨k,hk'⟩ = walk.getVert k := by
    rw [walk.getVert_eq_support_getElem hk]
    have less : k < walk.support.length := by
      rw [Walk.length_support]
      omega
    have same (xs ys : List Vtx) (eq : xs = ys) (a : k < xs.length) (b : k < ys.length) :
        xs.get ⟨k,a⟩ = ys.get ⟨k,b⟩ := by subst ys; rfl
    exact ⟨support ▸ less,same _ _ support.symm _ less⟩
  obtain ⟨ki,pi⟩ := position i hi
  obtain ⟨kj,pj⟩ := position j hj
  rcases chordless ⟨i,ki⟩ ⟨j,kj⟩ (by rw [pi, pj, ix, jy]; exact edge) with h | h
  · change i+1 = j at h
    have nextEdge := walk.toSubgraph_adj_getVert (show i < walk.length by omega)
    rwa [h,ix,jy] at nextEdge
  · change j+1 = i at h
    have nextEdge := walk.toSubgraph_adj_getVert (show j < walk.length by omega)
    rw [h,jy,ix] at nextEdge
    exact nextEdge.symm

theorem lower : 50 ≤ LongestSnakeInTheBox 7 := by
  unfold LongestSnakeInTheBox LongestSnakeInGraph
  apply le_csSup
  · use 127
    rintro k ⟨S,hS,a,b,p,hPath,rfl,rfl⟩
    have cardinal : Fintype.card Vtx = 128 := by decide +kernel
    have le := hPath.length_lt
    rw [cardinal] at le
    exact Nat.le_of_lt_succ le
  · exact ⟨walk.toSubgraph,induced,_,_,walk,isPath,rfl,length⟩

def crossingAxis : Fin 7 := 6

theorem unique_crossing : OneAxis.OnceAt walk crossingAxis 25 := by
  have checked : ∀ j : Fin 50,
      (decide (crossingAxis ∈ walk.getVert j.val) ≠
       decide (crossingAxis ∈ walk.getVert (j.val+1))) ↔ j.val = 25 := by decide +kernel
  refine ⟨by rw [length]; decide, ?_⟩
  intro j hj
  exact checked ⟨j,length ▸ hj⟩

theorem sharp_pair : OneAxis.Pair 25 24 := by
  have pair := OneAxis.split_at walk isPath induced crossingAxis 25 unique_crossing
  rw [length] at pair
  exact pair

#print axioms lower
#print axioms sharp_pair

end SnakeWitness50
