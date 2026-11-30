import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Int.Basic

namespace Erdos64Haar

open SimpleGraph

variable {A V I J : Type*}

/-- The bipartite graph with shifts `0`, `u`, and `v` from the `false` side. -/
def graph [Add A] (u v : A) : SimpleGraph (Bool × A) where
  Adj
    | (false, x), (true, y) | (true, y), (false, x) => y = x ∨ y = x + u ∨ y = x + v
    | _, _ => False
  symm := ⟨by rintro ⟨(_ | _), _⟩ ⟨(_ | _), _⟩ <;> exact id⟩
  loopless := ⟨by rintro ⟨(_ | _), _⟩ <;> exact id⟩

instance [Add A] [DecidableEq A] (u v : A) : DecidableRel (graph u v).Adj := by
  rintro ⟨(_ | _), _⟩ ⟨(_ | _), _⟩ <;> unfold graph <;> dsimp <;> infer_instance

/-- The two Boolean values give the bipartition. -/
theorem isBipartite [Add A] (u v : A) : (graph u v).IsBipartite := by
  apply SimpleGraph.IsBipartiteWith.isBipartite
    (s := {p : Bool × A | p.1 = false}) (t := {p : Bool × A | p.1 = true})
  constructor
  · simp [Set.disjoint_left]
  · rintro ⟨(_ | _), _⟩ ⟨(_ | _), _⟩ <;> simp [graph]

/-- Three distinct shifts give degree three at every vertex. -/
theorem isRegularOfDegree [Fintype A] [DecidableEq A] [AddCommGroup A] (u v : A)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) : (graph u v).IsRegularOfDegree 3 := by
  rintro ⟨(_ | _), x⟩
  · have h : (graph u v).neighborFinset (false, x) = {(true, x), (true, x + u), (true, x + v)} := by
      ext ⟨b, y⟩
      rw [mem_neighborFinset]
      cases b <;> simp [graph]
    rw [← card_neighborFinset_eq_degree, h]
    have h₁ : (true, x + u) ≠ (true, x + v) := by simp [huv]
    have h₂ : (true, x) ∉ ({(true, x + u), (true, x + v)} : Finset (Bool × A)) := by
      simp [eq_comm (a := x), hu, hv]
    rw [Finset.card_insert_of_notMem h₂, Finset.card_pair h₁]
  · have h : (graph u v).neighborFinset (true, x) = {(false, x), (false, x - u), (false, x - v)} := by
      ext ⟨b, y⟩
      rw [mem_neighborFinset]
      cases b <;> simp [graph, eq_sub_iff_add_eq, @eq_comm _ x]
    rw [← card_neighborFinset_eq_degree, h]
    have h₁ : (false, x - u) ≠ (false, x - v) := by simp [huv]
    have h₂ : (false, x) ∉ ({(false, x - u), (false, x - v)} : Finset (Bool × A)) := by
      simp [@eq_comm _ x, hu, hv]
    rw [Finset.card_insert_of_notMem h₂, Finset.card_pair h₁]

theorem minDegree_eq_three [Fintype A] [DecidableEq A] [AddCommGroup A] (u v : A)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) : (graph u v).minDegree = 3 :=
  (isRegularOfDegree u v hu hv huv).minDegree_eq

/-- A simple cycle can be certified by its distinct vertices in cyclic order. -/
theorem cycleOfChain {G : SimpleGraph V} (x : V) (xs : List V)
    (hchain : List.IsChain G.Adj (x :: (xs ++ [x]))) (hlen : 3 ≤ (x :: xs).length)
    (hn : (x :: xs).Nodup) : ∃ c : G.Walk x x, c.IsCycle ∧ c.length = (x :: xs).length := by
  let l := x :: (xs ++ [x])
  have hne : l ≠ [] := List.cons_ne_nil _ _
  have hlast : l.getLast hne = x := List.getLast_append_singleton (x :: xs)
  let c : G.Walk x x := (Walk.ofSupport l hne hchain).copy rfl hlast
  have hs : c.support = l :=
    (Walk.support_copy (Walk.ofSupport l hne hchain) rfl hlast).trans
      (Walk.support_ofSupport hne hchain)
  have hl : c.length = (x :: xs).length := by
    calc
      c.length = (Walk.ofSupport l hne hchain).length := Walk.length_copy _ rfl hlast
      _ = l.length - 1 := Walk.length_ofSupport hne hchain
      _ = (x :: xs).length := by simp [l]
  have hnon : ¬ c.Nil := by
    intro h
    have hz : c.length = 0 := by rw [h.eq_nil]; rfl
    omega
  refine ⟨c, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hl ▸ hlen⟩, hl⟩
  rw [Walk.isPath_def, c.support_tail_of_not_nil hnon, hs]
  exact List.nodup_append_comm.mp hn

/-- The adjacency relation obtained by tagging the two sides of an incidence relation. -/
def patchAdj (r : I → I → Prop) : Bool × I → Bool × I → Prop
  | (false, i), (true, j) | (true, j), (false, i) => r i j
  | _, _ => False

instance (r : I → I → Prop) [DecidableRel r] : DecidableRel (patchAdj r) := by
  rintro ⟨(_ | _), _⟩ ⟨(_ | _), _⟩ <;> unfold patchAdj <;> infer_instance

/-- Apply the corresponding vertex map for each side of an incidence relation. -/
def patchVertex (left right : I → V) : Bool × I → V
  | (false, i) => left i
  | (true, i) => right i

/-- A cycle certificate in a labeled bipartite patch of any graph. -/
theorem patchCycle {G : SimpleGraph V} (left right : I → V) (r : I → I → Prop)
    (edge : ∀ i j, r i j → G.Adj (left i) (right j)) (x : Bool × I) (xs : List (Bool × I))
    (hchain : List.IsChain (patchAdj r) (x :: (xs ++ [x]))) (hlen : 3 ≤ (x :: xs).length)
    (hn : ((x :: xs).map (patchVertex left right)).Nodup) :
    ∃ c : G.Walk (patchVertex left right x) (patchVertex left right x),
      c.IsCycle ∧ c.length = (x :: xs).length := by
  have hadj : ∀ p q, patchAdj r p q → G.Adj (patchVertex left right p) (patchVertex left right q) := by
    rintro ⟨(_ | _), i⟩ ⟨(_ | _), j⟩ h
    · exact h.elim
    · exact edge i j h
    · exact (edge j i h).symm
    · exact h.elim
  have h := List.isChain_map_of_isChain (patchVertex left right) hadj hchain
  simp only [List.map_cons, List.map_append, List.map_nil] at h
  simpa using cycleOfChain (patchVertex left right x) (xs.map (patchVertex left right)) h
    (by simpa using hlen) hn

/-- The earlier and later labels for each pair of positions on the same side. -/
def sameSidePairs : List (Bool × I) → List (I × I)
  | [] => []
  | a :: l => (l.filterMap fun b => if a.1 = b.1 then some (a.2, b.2) else none) ++ sameSidePairs l

theorem pair_mem_sameSidePairs {l : List (Bool × I)} {a b : Bool × I}
    (hb : b ∈ l) (hs : a.1 = b.1) : (a.2, b.2) ∈ sameSidePairs (a :: l) :=
  List.mem_append_left _ <| List.mem_filterMap.mpr ⟨b, hb, if_pos hs⟩

theorem sameSidePairs_subset_cons (a : Bool × I) (l : List (Bool × I)) :
    sameSidePairs l ⊆ sameSidePairs (a :: l) := fun _ h => List.mem_append_right _ h

/-- Pairwise label disequalities suffice when the two vertex maps are injective and disjoint. -/
theorem nodup_patchVertex_of_pairs (F : I → J) (left right : J → V)
    (hl : Function.Injective left) (hr : Function.Injective right) (hd : ∀ i j, left i ≠ right j)
    (l : List (Bool × I)) (hne : ∀ p ∈ sameSidePairs l, F p.1 ≠ F p.2) :
    (l.map (patchVertex (left ∘ F) (right ∘ F))).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    refine ⟨?_, ih (fun p hp => hne p (sameSidePairs_subset_cons a l hp))⟩
    rintro b hb he
    obtain ⟨(_ | _), i⟩ := a
    all_goals obtain ⟨(_ | _), j⟩ := b
    · exact hne (i, j) (pair_mem_sameSidePairs hb rfl) (hl he.symm)
    · exact hd _ _ he.symm
    · exact hd _ _ he
    · exact hne (i, j) (pair_mem_sameSidePairs hb rfl) (hr he.symm)

/-- A patch certificate checked through adjacency and same-side label disequalities. -/
theorem patchCycleOfPairs {G : SimpleGraph V} (F : I → J) (left right : J → V)
    (hl : Function.Injective left) (hr : Function.Injective right) (hd : ∀ i j, left i ≠ right j)
    (r : I → I → Prop) (edge : ∀ i j, r i j → G.Adj (left (F i)) (right (F j)))
    (x : Bool × I) (xs : List (Bool × I)) (hchain : List.IsChain (patchAdj r) (x :: (xs ++ [x])))
    (hlen : 3 ≤ (x :: xs).length) (hne : ∀ p ∈ sameSidePairs (x :: xs), F p.1 ≠ F p.2) :
    ∃ c : G.Walk (patchVertex (left ∘ F) (right ∘ F) x) (patchVertex (left ∘ F) (right ∘ F) x),
      c.IsCycle ∧ c.length = (x :: xs).length :=
  patchCycle (left ∘ F) (right ∘ F) r edge x xs hchain hlen
    (nodup_patchVertex_of_pairs F left right hl hr hd _ hne)

abbrev Coord := ℤ × ℤ
abbrev LatticeVertex := Bool × Coord

/-- The honeycomb lattice with the same graph convention as `graph`. -/
abbrev lattice : SimpleGraph LatticeVertex := graph (1, 0) (0, 1)

/-- Evaluating integer coordinates at the two shifts. -/
def evaluate [AddCommGroup A] (u v : A) : Coord →+ A where
  toFun p := p.1 • u + p.2 • v
  map_zero' := by simp
  map_add' p q := by
    change (p.1 + q.1) • u + (p.2 + q.2) • v = (p.1 • u + p.2 • v) + (q.1 • u + q.2 • v)
    rw [add_zsmul, add_zsmul, add_add_add_comm]

@[simp] theorem evaluate_pair [AddCommGroup A] (u v : A) (i j : ℤ) :
    evaluate u v (i, j) = i • u + j • v := rfl

/-- The lattice vertex evaluated at the two shifts, keeping its side. -/
def vertex [AddCommGroup A] (u v : A) (p : LatticeVertex) : Bool × A :=
  (p.1, evaluate u v p.2)

theorem vertex_adj [AddCommGroup A] (u v : A) {p q : LatticeVertex} (h : lattice.Adj p q) :
    (graph u v).Adj (vertex u v p) (vertex u v q) := by
  obtain ⟨(_ | _), p⟩ := p
  all_goals obtain ⟨(_ | _), q⟩ := q
  all_goals simp only [lattice, graph, vertex] at h ⊢
  all_goals rcases h with h | h | h <;> simp [h, map_add]

/-- A lattice walk evaluates to a simple cycle when its endpoints agree and its interior
vertices remain distinct. -/
theorem latticeWalkCycle [AddCommGroup A] (u v : A)
    (x : LatticeVertex) (xs : List LatticeVertex) (y : LatticeVertex)
    (hchain : List.IsChain lattice.Adj (x :: (xs ++ [y]))) (hclose : vertex u v y = vertex u v x)
    (hlen : 3 ≤ (x :: xs).length)
    (hn : ((x :: xs).map (vertex u v)).Nodup) :
    ∃ c : (graph u v).Walk (vertex u v x) (vertex u v x), c.IsCycle ∧ c.length = (x :: xs).length := by
  have h := List.isChain_map_of_isChain (vertex u v) (fun _ _ => vertex_adj u v) hchain
  simp only [List.map_cons, List.map_append, List.map_nil, hclose] at h
  simp only [List.map_cons] at hn
  simpa using cycleOfChain (vertex u v x) (xs.map (vertex u v)) h (by simpa using hlen) hn

/-- A lattice cycle remains simple when its evaluated vertices are distinct. -/
theorem latticeCycle [AddCommGroup A] (u v : A) (x : LatticeVertex) (xs : List LatticeVertex)
    (hchain : List.IsChain lattice.Adj (x :: (xs ++ [x]))) (hlen : 3 ≤ (x :: xs).length)
    (hn : ((x :: xs).map (vertex u v)).Nodup) :
    ∃ c : (graph u v).Walk (vertex u v x) (vertex u v x), c.IsCycle ∧ c.length = (x :: xs).length :=
  latticeWalkCycle u v x xs x hchain rfl hlen hn

/-- Differences between earlier and later vertices on the same side of a listed cycle. -/
def differences : List LatticeVertex → List Coord
  | [] => []
  | a :: l => (l.filterMap fun b => if a.1 = b.1 then some (a.2 - b.2) else none) ++ differences l

/-- The evaluated vertices are distinct exactly when all same-side differences stay nonzero. -/
theorem nodup_map_vertex_iff [AddCommGroup A] (u v : A) (l : List LatticeVertex) :
    (l.map (vertex u v)).Nodup ↔ ∀ d ∈ differences l, evaluate u v d ≠ 0 := by
  induction l with
  | nil => simp [differences]
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons, ih, differences, List.mem_append, or_imp, forall_and]
    have h : ∀ b : LatticeVertex,
        vertex u v a ≠ vertex u v b ↔ a.1 = b.1 → evaluate u v (a.2 - b.2) ≠ 0 := by
      intro b
      simp [vertex, Prod.mk.injEq, map_sub, sub_eq_zero]
    simp only [List.mem_map, not_exists, not_and, List.mem_filterMap]
    refine and_congr_left' ⟨?_, ?_⟩
    · rintro ha d ⟨b, hb, he⟩
      have ht : a.1 = b.1 := by split at he <;> simp_all
      rw [if_pos ht, Option.some_inj] at he
      subst d
      exact (h b).mp (fun hEq => ha b hb hEq.symm) ht
    · intro ha b hb hEq
      have ht : a.1 = b.1 := congrArg (fun p : Bool × A => p.1) hEq.symm
      exact (h b).mpr (fun _ => ha _ ⟨b, hb, if_pos ht⟩) hEq.symm

/-- A lattice walk gives a simple quotient cycle when the endpoint difference evaluates to
zero and all listed same-side differences remain nonzero. -/
theorem latticeWalkCycleOfDifferences [AddCommGroup A] (u v : A)
    (x : LatticeVertex) (xs : List LatticeVertex) (y : LatticeVertex)
    (hchain : List.IsChain lattice.Adj (x :: (xs ++ [y])))
    (hside : y.1 = x.1) (hclose : evaluate u v (y.2 - x.2) = 0)
    (hlen : 3 ≤ (x :: xs).length) (h : ∀ d ∈ differences (x :: xs), evaluate u v d ≠ 0) :
    ∃ c : (graph u v).Walk (vertex u v x) (vertex u v x), c.IsCycle ∧ c.length = (x :: xs).length := by
  have heq : vertex u v y = vertex u v x :=
    Prod.ext hside (sub_eq_zero.mp (by simpa only [map_sub, vertex] using hclose))
  exact latticeWalkCycle u v x xs y hchain heq hlen ((nodup_map_vertex_iff u v _).mpr h)

/-- A simple cycle from a closed lattice certificate and nonzero same-side differences. -/
theorem latticeCycleOfDifferences [AddCommGroup A] (u v : A)
    (x : LatticeVertex) (xs : List LatticeVertex)
    (hchain : List.IsChain lattice.Adj (x :: (xs ++ [x]))) (hlen : 3 ≤ (x :: xs).length)
    (h : ∀ d ∈ differences (x :: xs), evaluate u v d ≠ 0) :
    ∃ c : (graph u v).Walk (vertex u v x) (vertex u v x), c.IsCycle ∧ c.length = (x :: xs).length :=
  latticeCycle u v x xs hchain hlen ((nodup_map_vertex_iff u v _).mpr h)

end Erdos64Haar
