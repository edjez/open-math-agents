import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1
import Mathlib

/-! Project an induced cube path at its unique crossing of a coordinate. -/
namespace OneAxis
open SimpleGraph Finset SnakeInBox symmDiff
abbrev Vtx (d : ℕ) := Finset (Fin d)

/-- A pair of six-dimensional snakes starting together and otherwise vertex-disjoint. -/
def Pair (u v : ℕ) : Prop :=
  ∃ s a b : Vtx 6, ∃ p : (Hypercube 6).Walk s a, ∃ q : (Hypercube 6).Walk s b,
    p.IsPath ∧ p.toSubgraph.IsInduced ∧ q.IsPath ∧ q.toSubgraph.IsInduced ∧
    p.length = u ∧ q.length = v ∧ ∀ x ∈ p.support, x ∈ q.support → x = s

private theorem cube_adj {d : ℕ} (x y : Vtx d) :
    (Hypercube d).Adj x y ↔ (x ∆ y).card = 1 := by
  rw [Hypercube, fromRel_adj, symmDiff_comm y x, or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h

def project {d : ℕ} (axis : Fin (d+1)) (x : Vtx (d+1)) : Vtx d :=
  univ.filter (fun i => axis.succAbove i ∈ x)

private theorem projected_distance {d : ℕ} (axis : Fin (d+1)) (x y : Vtx (d+1)) :
    (x ∆ y).card = (project axis x ∆ project axis y).card +
      (if decide (axis ∈ x) = decide (axis ∈ y) then 0 else 1) := by
  let emb : Fin d ↪ Fin (d+1) := ⟨axis.succAbove,Fin.succAbove_right_injective⟩
  have eqn : (project axis x ∆ project axis y).map emb = (x ∆ y).erase axis := by
    ext i
    by_cases e : i = axis
    · subst i
      simp [Finset.mem_map,emb,Fin.succAbove_ne]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
      change emb j ∈ _ ↔ _
      rw [Finset.mem_map']
      simp [project,Finset.mem_symmDiff,Fin.succAbove_ne]
  have cards := congrArg Finset.card eqn
  rw [card_map] at cards
  by_cases h : decide (axis ∈ x) = decide (axis ∈ y)
  · have miss : axis ∉ x ∆ y := by
      simp only [mem_symmDiff]
      simp only [decide_eq_decide] at h
      tauto
    rw [erase_eq_of_notMem miss] at cards
    simpa [h] using cards.symm
  · have hit : axis ∈ x ∆ y := by
      simp only [mem_symmDiff]
      simp only [decide_eq_decide] at h
      tauto
    rw [if_neg h,cards,card_erase_add_one hit]

private theorem same_face {d : ℕ} {axis : Fin (d+1)} {x y : Vtx (d+1)}
    (same : decide (axis ∈ x) = decide (axis ∈ y)) :
    ((Hypercube (d+1)).Adj x y ↔ (Hypercube d).Adj (project axis x) (project axis y)) ∧
    (x = y ↔ project axis x = project axis y) := by
  have h := projected_distance axis x y
  simp only [if_pos same,Nat.add_zero] at h
  refine ⟨by simp only [cube_adj,h], ⟨congrArg _,fun e => ?_⟩⟩
  simpa [e] using h

private theorem opposite {d : ℕ} {axis : Fin (d+1)} {x y : Vtx (d+1)}
    (diff : decide (axis ∈ x) ≠ decide (axis ∈ y)) :
    (Hypercube (d+1)).Adj x y ↔ project axis x = project axis y := by
  rw [cube_adj,projected_distance,if_neg diff]
  simp

private structure Trace {V : Type*} (G : SimpleGraph V) (n : ℕ) (v : ℕ → V) : Prop where
  inj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j
  adj : ∀ i ≤ n, ∀ j ≤ n, G.Adj (v i) (v j) ↔ i+1=j ∨ j+1=i

private theorem trace_of_path {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) : Trace G p.length p.getVert := by
  have inj (i : ℕ) (hi : i ≤ p.length) (j : ℕ) (hj : j ≤ p.length) (eqn : p.getVert i=p.getVert j) :
      i=j := hp.getVert_injOn hi hj eqn
  refine ⟨inj,?_⟩
  intro i hI j hJ
  constructor
  · intro edge
    have r := hi (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support i))
      (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support j)) edge
    obtain ⟨k,eqn,bound⟩ := p.toSubgraph_adj_iff.mp r
    rcases Sym2.eq_iff.mp eqn with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact .inl (by have := inj k (by omega) i hI h₁; have := inj (k+1) (by omega) j hJ h₂; omega)
    · exact .inr (by have := inj k (by omega) j hJ h₁; have := inj (k+1) (by omega) i hI h₂; omega)
  · rintro (rfl|rfl)
    · exact p.adj_getVert_succ (by omega)
    · exact (p.adj_getVert_succ (by omega)).symm

/-- Realize a sequence with prescribed consecutive adjacencies. -/
private theorem realize_walk {V : Type*} {G : SimpleGraph V} (n : ℕ) (v : ℕ → V)
    (steps : ∀ i < n, G.Adj (v i) (v (i+1))) :
    ∃ p : G.Walk (v 0) (v n), p.length = n ∧ ∀ i ≤ n, p.getVert i = v i := by
  induction n generalizing v with
  | zero => exact ⟨.nil,rfl,by intro i hi; simp_all⟩
  | succ n ih =>
    obtain ⟨p,len,verts⟩ := ih (fun i => v (i+1)) (fun i hi => steps (i+1) (by omega))
    refine ⟨.cons (steps 0 (by omega)) p,by simp [len],?_⟩
    rintro (_|i) hi
    · rfl
    · exact verts i (by omega)

private theorem realize_trace {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} {v : ℕ → V}
    (t : Trace G n v) : ∃ p : G.Walk (v 0) (v n), p.IsPath ∧ p.toSubgraph.IsInduced ∧
      p.length = n ∧ ∀ x ∈ p.support, ∃ i ≤ n, v i = x := by
  obtain ⟨p,len,verts⟩ := realize_walk n v (fun i hi => (t.adj i (by omega) (i+1) (by omega)).mpr (.inl rfl))
  have cover (x : V) (mem : x ∈ p.support) : ∃ i ≤ n, v i = x := by
    obtain ⟨i,e,bound⟩ := Walk.mem_support_iff_exists_getVert.mp mem
    rw [len] at bound
    exact ⟨i,bound,(verts i bound).symm.trans e⟩
  refine ⟨p,(Walk.IsPath.getVert_injOn_iff p).mp ?_,?_,len,cover⟩
  · intro i hi j hj eqn
    change i ≤ p.length at hi
    change j ≤ p.length at hj
    rw [len] at hi hj
    exact t.inj i hi j hj (by simpa only [verts i hi,verts j hj] using eqn)
  · intro x hx y hy edge
    obtain ⟨i,hi,rfl⟩ := cover x (p.mem_verts_toSubgraph.mp hx)
    obtain ⟨j,hj,rfl⟩ := cover y (p.mem_verts_toSubgraph.mp hy)
    rcases (t.adj i hi j hj).mp edge with rfl|rfl
    · simpa only [verts i hi,verts (i+1) hj] using p.toSubgraph_adj_getVert (show i < p.length by omega)
    · simpa only [verts j hj,verts (j+1) hi] using (p.toSubgraph_adj_getVert (show j < p.length by omega)).symm


private theorem copy_induced {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (p : G.Walk a b) (left : a=c) (right : b=d) (h : p.toSubgraph.IsInduced) :
    (p.copy left right).toSubgraph.IsInduced := by
  subst c d
  exact h

/-- A step changes the selected coordinate precisely at the edge with index k. -/
def OnceAt {d : ℕ} {a b : Vtx d} (p : (Hypercube d).Walk a b) (axis : Fin d) (k : ℕ) : Prop :=
  k < p.length ∧ ∀ j < p.length,
    (decide (axis ∈ p.getVert j) ≠ decide (axis ∈ p.getVert (j+1))) ↔ j = k

/-- Reverse the prefix and project both faces onto the other six coordinates. -/
theorem split_at {a b : Vtx 7} (p : (Hypercube 7).Walk a b)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) (axis : Fin 7) (k : ℕ) (once : OnceAt p axis k) :
    Pair k (p.length-(k+1)) := by
  obtain ⟨hk,changes⟩ := once
  let side (i : ℕ) := decide (axis ∈ p.getVert i)
  let L (i : ℕ) := project axis (p.getVert (k-i))
  let R (j : ℕ) := project axis (p.getVert (k+1+j))
  have flip : side k ≠ side (k+1) := (changes k hk).mpr rfl
  have step (i : ℕ) (h : i < p.length) (ne : i ≠ k) : side i = side (i+1) := by
    by_contra diff
    exact ne ((changes i h).mp diff)
  have left0 (i : ℕ) (bound : i ≤ k) : side i = side 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (step i (by omega) (by omega)).symm.trans (ih (by omega))
  have left (i : ℕ) : side (k-i) = side k := (left0 _ (by omega)).trans (left0 k (by omega)).symm
  have right (j : ℕ) (bound : j ≤ p.length-(k+1)) : side (k+1+j) = side (k+1) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (step (k+1+j) (by omega) (by omega)).symm.trans (ih (by omega))
  have t := trace_of_path p hp hi
  have tl : Trace (Hypercube 6) k L := by
    constructor
    · intro i bi j bj e
      have h := (same_face ((left i).trans (left j).symm)).2.mpr e
      have := t.inj (k-i) (by omega) (k-j) (by omega) h
      omega
    · intro i bi j bj
      change (Hypercube 6).Adj (project axis _) (project axis _) ↔ _
      rw [← (same_face ((left i).trans (left j).symm)).1,t.adj _ (by omega) _ (by omega)]
      omega
  have tr : Trace (Hypercube 6) (p.length-(k+1)) R := by
    constructor
    · intro i bi j bj e
      have h := (same_face ((right i bi).trans (right j bj).symm)).2.mpr e
      have := t.inj (k+1+i) (by omega) (k+1+j) (by omega) h
      omega
    · intro i bi j bj
      change (Hypercube 6).Adj (project axis _) (project axis _) ↔ _
      rw [← (same_face ((right i bi).trans (right j bj).symm)).1,t.adj _ (by omega) _ (by omega)]
      omega
  have start : L 0 = R 0 := (opposite flip).mp (p.adj_getVert_succ hk)
  obtain ⟨l,lh,li,lenL,coverL⟩ := realize_trace tl
  obtain ⟨r,rh,ri,lenR,coverR⟩ := realize_trace tr
  refine ⟨L 0,L k,R (p.length-(k+1)),l,r.copy start.symm rfl,
    lh,li,by simpa using rh,copy_induced r _ _ ri,lenL,by simpa using lenR,?_⟩
  intro x xl xr
  obtain ⟨i,bi,ei⟩ := coverL x xl
  obtain ⟨j,bj,ej⟩ := coverR x (by simpa using xr)
  have diff : side (k-i) ≠ side (k+1+j) := by rw [left,right j bj]; exact flip
  have edge := (opposite diff).mpr (ei.trans ej.symm)
  have near := (t.adj (k-i) (by omega) (k+1+j) (by omega)).mp edge
  have zero : i = 0 := by omega
  exact ei.symm.trans (congrArg L zero)

private theorem path_bound {a b : Vtx 6} (p : (Hypercube 6).Walk a b)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) : p.length ≤ LongestSnakeInTheBox 6 := by
  apply le_csSup (s := {k | ∃ S, IsSnakeInGraphOfLength (Hypercube 6) S k})
  · refine ⟨Fintype.card (Vtx 6),?_⟩
    rintro k ⟨S,_,a,b,q,hq,_,rfl⟩
    exact hq.length_lt.le
  · exact ⟨p.toSubgraph,hi,a,b,p,hp,rfl,rfl⟩

theorem pair_swap {u v : ℕ} (h : Pair u v) : Pair v u := by
  obtain ⟨s,a,b,p,q,hp,ip,hq,iq,lp,lq,overlap⟩ := h
  exact ⟨s,b,a,q,p,hq,iq,hp,ip,lq,lp,fun x hq hp => overlap x hp hq⟩

theorem split_51 (cap : LongestSnakeInTheBox 6 ≤ 26) {a b : Vtx 7} (p : (Hypercube 7).Walk a b)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) (length : p.length = 51)
    (axis : Fin 7) (crossing : ∃ k, OnceAt p axis k) : Pair 24 26 ∨ Pair 25 25 := by
  obtain ⟨k,once⟩ := crossing
  have pair := split_at p hp hi axis k once
  have bounds {u v : ℕ} (h : Pair u v) : u ≤ 26 ∧ v ≤ 26 := by
    obtain ⟨_,_,_,p,q,hp,ip,hq,iq,rfl,rfl,_⟩ := h
    exact ⟨(path_bound p hp ip).trans cap,(path_bound q hq iq).trans cap⟩
  obtain ⟨lo,up⟩ := bounds pair
  rw [length] at pair up
  have hk := once.1
  have cases : k=24 ∨ k=25 ∨ k=26 := by omega
  rcases cases with rfl|rfl|rfl
  · exact .inl pair
  · exact .inr pair
  · exact .inl (pair_swap pair)

end OneAxis
