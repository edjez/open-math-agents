import Mathlib

/-! Forward direction of the selected-vertex and directed-rank encoding.
The trace-of-walk argument follows the local OneAxis formalization. -/
namespace SnakeSAT
open SimpleGraph Finset

structure Trace {V : Type} (G : SimpleGraph V) (n : ℕ) where
  vertex : Fin (n+1) → V
  inj : Function.Injective vertex
  adjacent : ∀ i j, G.Adj (vertex i) (vertex j) ↔ i.val+1=j.val ∨ j.val+1=i.val

def prefixOfWalk {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hi : p.toSubgraph.IsInduced)
    (n : ℕ) (bound : n ≤ p.length) : Trace G n where
  vertex i := p.getVert i.val
  inj := by
    intro i j eqn
    apply Fin.ext
    exact hp.getVert_injOn (by have := i.isLt; change i.val ≤ p.length; omega)
      (by have := j.isLt; change j.val ≤ p.length; omega) eqn
  adjacent := by
    intro i j
    have ib := i.isLt
    have jb := j.isLt
    have inj (k : ℕ) (hk : k ≤ p.length) (l : ℕ) (hl : l ≤ p.length)
        (eqn : p.getVert k = p.getVert l) : k = l := hp.getVert_injOn hk hl eqn
    constructor
    · intro edge
      have r := hi (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support i.val))
        (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support j.val)) edge
      obtain ⟨k,eqn,hk⟩ := p.toSubgraph_adj_iff.mp r
      rcases Sym2.eq_iff.mp eqn with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · have := inj k (by omega) i.val (by omega) h₁
        have := inj (k+1) (by omega) j.val (by omega) h₂
        exact .inl (by omega)
      · have := inj k (by omega) j.val (by omega) h₁
        have := inj (k+1) (by omega) i.val (by omega) h₂
        exact .inr (by omega)
    · rintro (h|h)
      · rw [← h]
        exact p.adj_getVert_succ (by omega)
      · rw [← h]
        exact (p.adj_getVert_succ (by omega)).symm

def Trace.middle {V : Type} {G : SimpleGraph V} (t : Trace G 51) : Trace G 45 where
  vertex i := t.vertex ⟨i.val+3, by have := i.isLt; omega⟩
  inj := by
    intro i j he
    have hh := congrArg Fin.val (t.inj he)
    apply Fin.ext
    simpa using hh
  adjacent := by
    intro i j
    rw [t.adjacent]
    simp

theorem middle_avoids_deleted_neighborhoods {V : Type} {G : SimpleGraph V} (t : Trace G 51)
    (i : Fin 46) (j : Fin 52) (hj : j.val ≤ 2 ∨ 49 ≤ j.val) :
    t.middle.vertex i ≠ t.vertex j ∧
    (G.Adj (t.middle.vertex i) (t.vertex j) ↔
      (i.val = 0 ∧ j.val = 2) ∨ (i.val = 45 ∧ j.val = 49)) := by
  have ib := i.isLt
  constructor
  · intro h
    have he := congrArg Fin.val (t.inj h)
    change i.val + 3 = j.val at he
    omega
  · change G.Adj (t.vertex ⟨i.val+3,_⟩) (t.vertex j) ↔ _
    rw [t.adjacent]
    change (i.val+3+1 = j.val ∨ j.val+1 = i.val+3) ↔ _
    omega

section Directed
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {n : ℕ}

noncomputable def Trace.position (t : Trace G n) (v : V) : Fin (n+1) :=
  Function.invFun t.vertex v

@[simp] theorem Trace.position_vertex (t : Trace G n) (i) :
    t.position (t.vertex i) = i := Function.leftInverse_invFun t.inj i

def Trace.selected (t : Trace G n) : Finset V := univ.image t.vertex

@[simp] theorem Trace.mem_selected (t : Trace G n) (v : V) :
    v ∈ t.selected ↔ ∃ i, t.vertex i = v := by simp [Trace.selected]

theorem Trace.selected_card (t : Trace G n) : t.selected.card = n+1 := by
  simp [Trace.selected,card_image_of_injective _ t.inj]

def Trace.arc (t : Trace G n) (u v : V) : Prop :=
  u ∈ t.selected ∧ v ∈ t.selected ∧ (t.position u).val+1 = (t.position v).val

@[simp] theorem Trace.arc_vertex (t : Trace G n) (i j) :
    t.arc (t.vertex i) (t.vertex j) ↔ i.val+1=j.val := by simp [Trace.arc]

theorem Trace.selected_edge (t : Trace G n) {u v : V} (hu : u ∈ t.selected) (hv : v ∈ t.selected) :
    G.Adj u v ↔ t.arc u v ∨ t.arc v u := by
  obtain ⟨i,rfl⟩ := (t.mem_selected u).mp hu
  obtain ⟨j,rfl⟩ := (t.mem_selected v).mp hv
  simp [t.adjacent]

theorem Trace.pred_unique (t : Trace G n) {u u' v : V} (h : t.arc u v) (h' : t.arc u' v) :
    u = u' := by
  obtain ⟨i,rfl⟩ := (t.mem_selected u).mp h.1
  obtain ⟨j,rfl⟩ := (t.mem_selected u').mp h'.1
  obtain ⟨k,rfl⟩ := (t.mem_selected v).mp h.2.1
  rw [t.arc_vertex] at h h'
  exact congrArg t.vertex (Fin.ext (by omega))

theorem Trace.succ_unique (t : Trace G n) {u v v' : V} (h : t.arc u v) (h' : t.arc u v') :
    v = v' := by
  obtain ⟨i,rfl⟩ := (t.mem_selected u).mp h.1
  obtain ⟨j,rfl⟩ := (t.mem_selected v).mp h.2.1
  obtain ⟨k,rfl⟩ := (t.mem_selected v').mp h'.2.1
  rw [t.arc_vertex] at h h'
  exact congrArg t.vertex (Fin.ext (by omega))

theorem Trace.predecessor (t : Trace G n) (i : Fin (n+1)) :
    (∃ u, t.arc u (t.vertex i)) ↔ i.val ≠ 0 := by
  constructor
  · rintro ⟨u,h⟩
    have hh := h.2.2
    rw [t.position_vertex] at hh
    omega
  · intro hi
    refine ⟨t.vertex ⟨i.val-1, by have := i.isLt; omega⟩,?_⟩
    rw [t.arc_vertex]
    change i.val-1+1=i.val
    omega

theorem Trace.successor (t : Trace G n) (i : Fin (n+1)) :
    (∃ v, t.arc (t.vertex i) v) ↔ i.val ≠ n := by
  constructor
  · rintro ⟨v,h⟩
    have hh := h.2.2
    have hb := (t.position v).isLt
    rw [t.position_vertex] at hh
    omega
  · intro hi
    refine ⟨t.vertex ⟨i.val+1, by have := i.isLt; omega⟩,?_⟩
    rw [t.arc_vertex]

theorem Trace.half_rank_step (t : Trace G n) {u v : V} (h : t.arc u v) :
    (t.position v).val/2 = (t.position u).val/2 + (t.position u).val % 2 := by
  have := h.2.2
  omega

end Directed
end SnakeSAT
