import Erdos64CellTemplates
import Erdos64WeightedGluing

namespace Erdos64ConcreteExpansion
open SimpleGraph Erdos64GluingWindows Erdos64SmallCells Erdos64WeightedGluing Erdos64CellTemplates
open scoped Classical
noncomputable section

variable {I V : Type*} [Fintype I] [DecidableEq I]

/-- A graph containing disjoint embedded copies of the five explicit cells.
Each base edge connects the corresponding indexed ports. -/
structure Expansion (B : SimpleGraph I) (G : SimpleGraph V) where
  kind : I → Kind
  ports : PortIndex B
  cell : ∀ i, graph (kind i) →g G
  inj : ∀ i, Function.Injective (cell i)
  disjoint : ∀ {i j}, i ≠ j → Disjoint (Set.range (cell i)) (Set.range (cell j))
  link : ∀ (i j : I) (h : B.Adj i j), G.Adj
    (cell i (port (kind i) (ports i ⟨j,h⟩))) (cell j (port (kind j) (ports j ⟨i,h.symm⟩)))

def Expansion.window {B : SimpleGraph I} {G : SimpleGraph V} (e : Expansion B G)
    (i : I) (a b : Fin 3) (h : a ≠ b) : Window G where
  entry := e.cell i (port (e.kind i) a)
  exit := e.cell i (port (e.kind i) b)
  inside := Set.range (e.cell i)
  lo := low (profile (e.kind i) a b)
  hi := high (profile (e.kind i) a b)
  ordered := (show ∀ j : Profile, low j ≤ high j by decide) _
  walks t ha hb := by
    obtain ⟨p,pp,len⟩ := port_path (e.kind i) a b h t ha hb
    refine ⟨p.map (e.cell i), (Walk.isPath_map_iff_of_injective (e.inj i)).mpr pp,
      by simpa only [Walk.length_map] using len, ?_⟩
    intro v hv
    rw [Walk.support_map,List.mem_map] at hv
    obtain ⟨j,_,rfl⟩ := hv
    exact ⟨j,rfl⟩

def next {m : ℕ} (j : Fin m) : Fin m :=
  if h : j.val + 1 < m then ⟨j.val+1,h⟩ else ⟨0,by omega⟩
def prev {m : ℕ} (j : Fin m) : Fin m :=
  if h : j.val=0 then ⟨m-1,by omega⟩ else ⟨j.val-1,by omega⟩

theorem next_val {m : ℕ} (j : Fin m) : (next j).val = if j.val+1 < m then j.val+1 else 0 := by
  unfold next; split <;> simp_all
theorem prev_val {m : ℕ} (j : Fin m) : (prev j).val = if j.val = 0 then m-1 else j.val-1 := by
  unfold prev; split <;> simp_all
@[simp] theorem prev_next {m : ℕ} (j : Fin m) : prev (next j) = j := by
  apply Fin.ext
  by_cases h : j.val+1 < m
  · have hz : (next j).val ≠ 0 := by rw [next_val,if_pos h]; omega
    rw [prev_val,if_neg hz,next_val,if_pos h]; omega
  · have hz : (next j).val = 0 := by rw [next_val,if_neg h]
    rw [prev_val,if_pos hz]
    have := j.isLt
    omega
@[simp] theorem next_prev {m : ℕ} (j : Fin m) : next (prev j) = j := by
  apply Fin.ext
  simp only [next_val,prev_val]
  have := j.isLt
  split_ifs <;> omega
theorem prev_ne_next {m : ℕ} (hm : 3 ≤ m) (j : Fin m) : prev j ≠ next j := by
  intro h
  have eq := congrArg Fin.val h
  simp only [next_val,prev_val] at eq
  have := j.isLt
  split_ifs at eq <;> omega

structure OrderedCycle (C : SimpleGraph I) where
  n : ℕ
  large : 3 ≤ n
  atVertex : Fin n ↪ I
  adj : ∀ j, C.Adj (atVertex j) (atVertex (next j))
  covers : ∀ v, (C.neighborSet v).Nonempty ↔ ∃ j, atVertex j = v

omit [Fintype I] [DecidableEq I] in
private theorem ofWalk {H : SimpleGraph I} {i : I} (p : H.Walk i i) (hp : p.IsCycle) :
    Nonempty (OrderedCycle p.toSubgraph.spanningCoe) := by
  let f : Fin p.length ↪ I := ⟨fun j => p.getVert j.val, by
    intro j k h
    exact Fin.ext (hp.getVert_injOn' (by show j.val ≤ _; omega) (by show k.val ≤ _; omega) h)⟩
  have step (j : Fin p.length) : p.getVert (j.val+1) = f (next j) := by
    change p.getVert (j.val+1) = p.getVert (next j).val
    unfold next
    split
    · rfl
    · have h : j.val+1 = p.length := by omega
      rw [h]; simp
  have adj (j : Fin p.length) : p.toSubgraph.spanningCoe.Adj (f j) (f (next j)) := by
    rw [← step]; exact p.toSubgraph_adj_getVert j.isLt
  refine ⟨⟨p.length,hp.three_le_length,f,adj,?_⟩⟩
  intro v
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨k,hedge,hk⟩ := p.toSubgraph_adj_iff.mp hu
    let j : Fin p.length := ⟨k,hk⟩
    have eq : s(f j, f (next j)) = s(v,u) := by rw [← step]; exact hedge
    rcases Sym2.eq_iff.mp eq with hv|hv
    · exact ⟨j,hv.1⟩
    · exact ⟨next j,hv.2⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,adj j⟩


private theorem two_cover {α : Type*} [Fintype α] (h : Fintype.card α = 2)
    (a b : α) (hab : a ≠ b) (c : α) : c = a ∨ c = b := by
  classical
  have both : ({a,b} : Finset α) = Finset.univ := Finset.eq_univ_of_card _ ((Finset.card_pair hab).trans h.symm)
  have hmem : c ∈ ({a,b} : Finset α) := both ▸ Finset.mem_univ c
  simpa using hmem

private theorem unused_ne : ∀ a b : Fin 3, a ≠ b → a ≠ unused a b ∧ b ≠ unused a b := by decide

theorem Expansion.contains_dyadic_refined {B : SimpleGraph I} {G : SimpleGraph V} (e : Expansion B G)
    (someEdge : (Erdos64BridgelessWeights.edges B).Nonempty)
    (noBridge : ∀ edge ∈ Erdos64BridgelessWeights.edges B, ¬ B.IsBridge edge)
    (density : Enough B (∑ i, kindSlack (e.kind i))) : ∃ k ≥ 2, cycleGraph (2^k) ⊑ G := by
  classical
  apply exists_dyadic_of_port_windows_refined e.ports e.kind (fun _ => 1) someEdge noBridge density
  intro H hH i p hp
  let C := p.toSubgraph.spanningCoe
  have hCB : C ≤ B := p.toSubgraph.spanningCoe_le.trans hH
  obtain ⟨c⟩ := ofWalk p hp
  let f := c.atVertex
  have before (j : Fin c.n) : C.Adj (f j) (f (prev j)) := by
    change p.toSubgraph.spanningCoe.Adj (f j) (f (prev j))
    simpa only [next_prev] using (c.adj (prev j)).symm
  have after (j : Fin c.n) : C.Adj (f j) (f (next j)) := c.adj j
  let leftN (j : Fin c.n) : C.neighborSet (f j) := ⟨f (prev j),before j⟩
  let rightN (j : Fin c.n) : C.neighborSet (f j) := ⟨f (next j),after j⟩
  have nd (j : Fin c.n) : leftN j ≠ rightN j := fun h =>
    prev_ne_next c.large j (f.injective (congrArg Subtype.val h))
  let indexPort (j : Fin c.n) (q : C.neighborSet (f j)) :=
    e.ports (f j) ⟨q.val, hCB q.property⟩
  have pinj (j : Fin c.n) : Function.Injective (indexPort j) := by
    intro a b h
    exact Subtype.ext (congrArg (fun q : B.neighborSet (f j) => q.val) ((e.ports _).injective h))
  let a (j : Fin c.n) := indexPort j (leftN j)
  let b (j : Fin c.n) := indexPort j (rightN j)
  have anb (j : Fin c.n) : a j ≠ b j := (pinj j).ne (nd j)
  let ix (v : I) : Fin c.n := if h : ∃ j, f j = v then h.choose else ⟨0, by have := c.large; omega⟩
  have index_f (j : Fin c.n) : ix (f j) = j := by
    have ex : ∃ t, f t = f j := ⟨j,rfl⟩
    simp only [ix,dif_pos ex]
    exact f.injective ex.choose_spec
  let w (v : I) := e.window v (a (ix v)) (b (ix v)) (anb _)
  have link (j : Fin c.n) : G.Adj (w (f j)).exit (w (f (next j))).entry := by
    change G.Adj (e.cell (f j) (port _ (b (ix (f j))))) (e.cell (f (next j)) (port _ (a (ix (f (next j))))))
    rw [index_f,index_f]
    simpa only [a,b,indexPort,leftN,rightN,prev_next] using e.link (f j) (f (next j)) (hCB (after j))
  let cells := List.ofFn (fun j => f j)
  have ndList : cells.Nodup := List.nodup_ofFn.mpr f.injective
  have notNil : cells ≠ [] := fun h => by
    have hh := congrArg List.length h
    simp [cells] at hh
    have := c.large
    omega
  let place : CycleWindows (I := I) G := {
    windows := w
    cells := cells
    distinct := ndList
    nonempty := notNil
    disjoint := fun h => e.disjoint h
    next := List.isChain_ofFn.mpr (fun j hj => by
      simpa only [next, dif_pos hj] using link (⟨j,by omega⟩ : Fin c.n))
    closing := by
      simp only [cells,List.getLast_ofFn,List.head_ofFn]
      have last : next (⟨c.n-1,by have := c.large; omega⟩ : Fin c.n) = ⟨0,by have := c.large; omega⟩ := by
        apply Fin.ext
        rw [next_val, if_neg (by simp; omega)]
      simpa only [last] using link (⟨c.n-1,by have := c.large; omega⟩ : Fin c.n) }
  refine ⟨place,fun v => unused (a (ix v)) (b (ix v)),?_,?_,?_,?_⟩
  · calc
      3 ≤ c.n := c.large
      _ = cells.toFinset.card := by rw [List.toFinset_card_of_nodup ndList]; simp [cells]
      _ = ∑ _v ∈ cells.toFinset, 1 := Finset.card_eq_sum_ones _
      _ ≤ place.lower := Finset.sum_le_sum (fun v _ =>
        (show ∀ j : Profile, 1 ≤ low j by decide) _)
  · intro v
    change v ∈ List.ofFn _ ↔ (C.neighborSet v).Nonempty
    rw [List.mem_ofFn,c.covers]
  · intro v hv j
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hv
    change indexPort t j ≠ unused (a (ix (f t))) (b (ix (f t)))
    rw [index_f]
    have two := hp.isCycles_spanningCoe_toSubgraph (show (C.neighborSet (f t)).Nonempty from ⟨_,after t⟩)
    have card : Fintype.card (C.neighborSet (f t)) = 2 := by
      rw [Fintype.card_eq_nat_card,Nat.card_coe_set_eq]; exact two
    change indexPort t j ≠ unused (a t) (b t)
    rcases two_cover card (leftN t) (rightN t) (nd t) j with rfl|rfl
    · exact (unused_ne _ _ (anb t)).1
    · exact (unused_ne _ _ (anb t)).2
  · exact fun v _ => ⟨rfl,rfl⟩

theorem Expansion.contains_dyadic {B : SimpleGraph I} {G : SimpleGraph V} (e : Expansion B G)
    (someEdge : (Erdos64BridgelessWeights.edges B).Nonempty)
    (noBridge : ∀ edge ∈ Erdos64BridgelessWeights.edges B, ¬ B.IsBridge edge)
    (density : 0 ≤ ∑ i, kindSlack (e.kind i)) : ∃ k ≥ 2, cycleGraph (2^k) ⊑ G :=
  e.contains_dyadic_refined someEdge noBridge (Or.inl density)

/-- An avoiding connected cubic expansion has total cell slack at most minus twelve. -/
theorem Expansion.contains_dyadic_of_slack {B : SimpleGraph I} {G : SimpleGraph V} (e : Expansion B G)
    (conn : B.Connected)
    (noBridge : ∀ edge ∈ Erdos64BridgelessWeights.edges B, ¬ B.IsBridge edge)
    (density : -11 ≤ ∑ i, kindSlack (e.kind i)) : ∃ k ≥ 2, cycleGraph (2^k) ⊑ G := by
  classical
  have cubic (i : I) : B.degree i = 3 := by
    rw [← card_neighborSet_eq_degree,Fintype.card_congr (e.ports i),Fintype.card_fin]
  have count : 8 ≤ (Erdos64BridgelessWeights.evenCount B : ℤ) := by
    exact_mod_cast Erdos64BridgelessWeights.eight_even_of_cubic conn cubic
  let half : Kind → ℤ := ![0,0,3,2,10]
  have single : ∀ k : Kind, kindSlack k = 2 * half k - 3 := by decide
  have sum : (∑ i, kindSlack (e.kind i)) = 2*(∑ i, half (e.kind i)) -
      (Fintype.card I : ℤ)*3 := by
    simp only [single, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hand : Fintype.card I * 3 = 2*B.edgeFinset.card := by
    simpa only [cubic,Finset.sum_const,Finset.card_univ,smul_eq_mul] using B.sum_degrees_eq_twice_card_edges
  have handZ : (Fintype.card I : ℤ)*3=2*(B.edgeFinset.card : ℤ) := by exact_mod_cast hand
  have margin : -10 ≤ ∑ i, kindSlack (e.kind i) := by omega
  obtain ⟨i⟩ := conn.nonempty
  let j := (e.ports i).symm 0
  have someEdge : (Erdos64BridgelessWeights.edges B).Nonempty := ⟨s(i,j.val),mem_edgeFinset.mpr j.property⟩
  apply e.contains_dyadic_refined someEdge noBridge (Or.inr ?_)
  have prod := mul_le_mul_of_nonneg_left margin (show 0 ≤ (Erdos64BridgelessWeights.evenCount B : ℤ) by omega)
  linarith

#print axioms Expansion.contains_dyadic_of_slack
#print axioms Expansion.contains_dyadic_refined
#print axioms Expansion.contains_dyadic
end
end Erdos64ConcreteExpansion
