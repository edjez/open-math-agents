import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! Soundness lemmas for a finite search on the labels of a longest path. -/

namespace Erdos64SmallEnumeration

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A simple path given by its vertices in path order. -/
def VertexPath (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj

/-- Only the length of a longest path is used in the search. -/
def LongestPath (p : List V) : Prop :=
  VertexPath G p ∧ ∀ q, VertexPath G q → q.length ≤ p.length

theorem VertexPath.length_le_card [Fintype V] {p : List V} (h : VertexPath G p) :
    p.length ≤ Fintype.card V := by
  classical
  rw [← List.toFinset_card_of_nodup h.1]
  exact Finset.card_le_univ p.toFinset

theorem exists_longestPath [Fintype V] (v : V) :
    ∃ p, LongestPath G p ∧ p ≠ [] := by
  classical
  let Good (n : ℕ) := ∃ p : List V, VertexPath G p ∧ p.length = n
  have singleton : Good 1 := ⟨[v], by simp [VertexPath], rfl⟩
  have card_one : 1 ≤ Fintype.card V :=
    VertexPath.length_le_card G (p := [v]) (by simp [VertexPath])
  obtain ⟨p, hp, hlen⟩ := Nat.findGreatest_spec (P := Good) card_one singleton
  refine ⟨p, ⟨hp, fun q hq ↦ ?_⟩, ?_⟩
  · rw [hlen]
    exact Nat.le_findGreatest (VertexPath.length_le_card G hq) ⟨q, hq, rfl⟩
  · intro he
    have hpos : 1 ≤ Nat.findGreatest Good (Fintype.card V) :=
      Nat.le_findGreatest card_one singleton
    simp [he] at hlen
    omega

theorem LongestPath.mem_of_adj_head {v w : V} {tail : List V}
    (h : LongestPath G (v :: tail)) (edge : G.Adj v w) : w ∈ v :: tail := by
  by_contra missing
  have extends_path : VertexPath G (w :: v :: tail) := by
    exact ⟨List.nodup_cons.mpr ⟨missing, h.1.1⟩,
      List.isChain_cons_cons.mpr ⟨edge.symm, h.1.2⟩⟩
  simpa using h.2 _ extends_path

theorem rotated_longest {p : List V} (h : LongestPath G p)
    {first : Fin p.length} {tail : List (Fin p.length)}
    (nodup : (first :: tail).Nodup) (length : (first :: tail).length = p.length)
    (chain : (first :: tail).IsChain (fun i j ↦ G.Adj (p.get i) (p.get j))) :
    LongestPath G (p.get first :: tail.map p.get) := by
  have hinj : Function.Injective p.get :=
    (List.nodup_iff_injective_get.mp h.1.1)
  refine ⟨⟨?_, (List.isChain_cons_map p.get).2 chain⟩, ?_⟩
  · exact nodup.map hinj
  · intro q hq
    simpa using (h.2 q hq).trans_eq length.symm

/-- A full-length path using labels already on the original longest path
certifies that the neighbors of its first vertex are all among those labels. -/
theorem rotated_endpoint_closed {p : List V} (h : LongestPath G p)
    {first : Fin p.length} {tail : List (Fin p.length)}
    (nodup : (first :: tail).Nodup) (length : (first :: tail).length = p.length)
    (chain : (first :: tail).IsChain (fun i j ↦ G.Adj (p.get i) (p.get j)))
    {w : V} (edge : G.Adj (p.get first) w) :
    ∃ j : Fin p.length, p.get j = w := by
  have hw := LongestPath.mem_of_adj_head G (rotated_longest G h nodup length chain) edge
  obtain ⟨j, _, hj⟩ := List.mem_map.mp (show w ∈ (first :: tail).map p.get from hw)
  exact ⟨j, hj⟩

/-- For a certified endpoint, counting its neighbors among the original path
labels gives its degree in the entire graph. -/
theorem degree_eq_comap [Fintype V] [DecidableRel G.Adj]
    {p : List V} (hp : p.Nodup) (i : Fin p.length)
    [DecidableRel (G.comap p.get).Adj]
    (closed : ∀ w, G.Adj (p.get i) w → ∃ j : Fin p.length, p.get j = w) :
    G.degree (p.get i) = (G.comap p.get).degree i := by
  let f : Fin p.length ↪ V := ⟨p.get, List.nodup_iff_injective_get.mp hp⟩
  let neighbors := (G.comap p.get).neighborFinset i
  have map_eq : neighbors.map f = G.neighborFinset (p.get i) := by
    ext w
    simp only [neighbors, Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj]
    constructor
    · rintro ⟨j, hj, hw⟩
      exact (show p.get j = w from hw) ▸ hj
    · intro hw
      obtain ⟨j, hj⟩ := closed w hw
      exact ⟨j, hj.symm ▸ hw, hj⟩
  rw [← G.card_neighborFinset_eq_degree, ← map_eq, Finset.card_map,
    ← (G.comap p.get).card_neighborFinset_eq_degree]

/-- Distinct labels with the cyclic successor edges give a cycle in the
ambient graph. -/
theorem cycle_of_successors {p : List V} (hp : p.Nodup) {k : ℕ}
    (label : Fin (k + 2) ↪ Fin p.length)
    (edges : ∀ i, G.Adj (p.get (label i)) (p.get (label (i + 1)))) :
    cycleGraph (k + 2) ⊑ G := by
  let f : Fin p.length ↪ V := ⟨p.get, List.nodup_iff_injective_get.mp hp⟩
  refine ⟨⟨⟨f ∘ label, ?_⟩, f.injective.comp label.injective⟩⟩
  intro a b h
  rcases cycleGraph_adj.mp h with h | h
  · have hb := sub_eq_iff_eq_add.mp h
    rw [Function.comp_apply, Function.comp_apply, hb, add_comm (1 : Fin (k + 2))]
    exact (edges b).symm
  · have hb := sub_eq_iff_eq_add.mp h
    rw [Function.comp_apply, Function.comp_apply, hb, add_comm (1 : Fin (k + 2))]
    exact edges a

/-- An endpoint of a simple path using all the available labels. -/
def HasEndpoint {n : ℕ} (Q : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ tail : List (Fin n), (v :: tail).Nodup ∧ (v :: tail).length = n ∧
    (v :: tail).IsChain Q.Adj

theorem HasEndpoint.mono {n : ℕ} {A Q : SimpleGraph (Fin n)} {v : Fin n}
    (h : HasEndpoint A v) (sub : A ≤ Q) : HasEndpoint Q v := by
  obtain ⟨tail, hn, hl, hc⟩ := h
  exact ⟨tail, hn, hl, hc.imp (fun _ _ h ↦ sub h)⟩

/-- The checked search may assume that the edges of the numbered path are
already present, and imposes minimum degrees only at certified endpoints. -/
def FiniteClaim (cap : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → n ≤ cap →
  ∀ (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj],
    (List.finRange n).IsChain Q.Adj →
    (∀ v, HasEndpoint Q v → (if v.val = 0 then 2 else 3) ≤ Q.degree v) →
    cycleGraph 4 ⊑ Q ∨ cycleGraph 8 ⊑ Q ∨ cycleGraph 16 ⊑ Q

/-- Soundness at an endpoint whose known degree is below the required degree.
An exhaustive choice may branch on one of its missing incident edges. -/
theorem forced_edge {n : ℕ} (A Q : SimpleGraph (Fin n))
    [DecidableRel A.Adj] [DecidableRel Q.Adj] {v mark : Fin n}
    (sub : A ≤ Q) (endpoint : HasEndpoint A v)
    (degrees : ∀ w, HasEndpoint Q w → (if w = mark then 2 else 3) ≤ Q.degree w)
    (deficit : A.degree v < (if v = mark then 2 else 3)) :
    ∃ w, Q.Adj v w ∧ ¬ A.Adj v w := by
  by_contra! no_missing
  have same : A.neighborFinset v = Q.neighborFinset v := by
    ext w
    simpa only [SimpleGraph.mem_neighborFinset] using
      (show A.Adj v w ↔ Q.Adj v w from ⟨fun h ↦ sub h, no_missing w⟩)
  have eqdegree : A.degree v = Q.degree v := by
    rw [← A.card_neighborFinset_eq_degree, ← Q.card_neighborFinset_eq_degree, same]
  have enough := degrees v (endpoint.mono sub)
  omega

/-- A branch may supply the entire deficit of a certified endpoint in one
step, without assuming the endpoint has its minimum possible degree. -/
theorem forced_neighbors {n : ℕ} (A Q : SimpleGraph (Fin n))
    [DecidableRel A.Adj] [DecidableRel Q.Adj] {v mark : Fin n}
    (sub : A ≤ Q) (endpoint : HasEndpoint A v)
    (degrees : ∀ w, HasEndpoint Q w → (if w = mark then 2 else 3) ≤ Q.degree w) :
    ∃ W : Finset (Fin n), W.card = (if v = mark then 2 else 3) - A.degree v ∧
      ∀ w ∈ W, Q.Adj v w ∧ ¬ A.Adj v w := by
  have nsub : A.neighborFinset v ⊆ Q.neighborFinset v := by
    intro w hw
    simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact sub hw
  have capacity : (if v = mark then 2 else 3) - A.degree v ≤
      (Q.neighborFinset v \ A.neighborFinset v).card := by
    rw [Finset.card_sdiff_of_subset nsub, Q.card_neighborFinset_eq_degree,
      A.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (degrees v (endpoint.mono sub)) _
  obtain ⟨W, hW, hcard⟩ := Finset.exists_subset_card_eq capacity
  refine ⟨W, hcard, fun w hw ↦ ?_⟩
  simpa only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] using hW hw

theorem of_finiteClaim [Fintype V] [DecidableRel G.Adj] {cap : ℕ}
    (checked : FiniteClaim cap) (r : V) (size : Fintype.card V ≤ cap)
    (root_degree : 2 ≤ G.degree r) (other_degree : ∀ v, v ≠ r → 3 ≤ G.degree v) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G := by
  classical
  obtain ⟨p, hp, hne, at_root⟩ :
      ∃ p : List V, LongestPath G p ∧ p ≠ [] ∧
        ∀ (i : Fin p.length) (tail : List V),
          LongestPath G (p.get i :: tail) → p.get i = r → i.val = 0 := by
    by_cases hr : ∃ tail, LongestPath G (r :: tail)
    · obtain ⟨tail, htail⟩ := hr
      refine ⟨r :: tail, htail, by simp, fun i _ _ hi ↦ ?_⟩
      have hget : (r :: tail).get ⟨0, by simp⟩ = r := rfl
      exact congrArg Fin.val (List.nodup_iff_injective_get.mp htail.1.1
        (hi.trans hget.symm))
    · obtain ⟨p, hp, hne⟩ := exists_longestPath G r
      refine ⟨p, hp, hne, fun i tail htail hi ↦ False.elim (hr ⟨tail, ?_⟩)⟩
      rwa [hi] at htail
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  let Q : SimpleGraph (Fin p.length) := G.comap p.get
  have chain : (List.finRange p.length).IsChain Q.Adj := by
    apply (List.isChain_map p.get).mp
    rw [← List.ofFn_eq_map, List.ofFn_get]
    exact hp.1.2
  have degrees (i) (hi : HasEndpoint Q i) : (if i.val = 0 then 2 else 3) ≤ Q.degree i := by
    obtain ⟨tail, nodup, len, hpath⟩ := hi
    have degree_eq : Q.degree i = G.degree (p.get i) := by
      exact (degree_eq_comap G hp.1.1 i
        (fun _ edge ↦ rotated_endpoint_closed G hp nodup len hpath edge)).symm
    rw [degree_eq]
    split_ifs with h
    · by_cases hi : p.get i = r
      · rw [hi]
        exact root_degree
      · exact (by decide : 2 ≤ 3).trans (other_degree _ hi)
    · exact other_degree _ (fun hi ↦
        h (at_root i _ (rotated_longest G hp nodup len hpath) hi))
  rcases checked p.length hpos ((VertexPath.length_le_card G hp.1).trans size)
      Q chain degrees with h | h | h
  all_goals
    have sub : Q ⊑ G := ⟨⟨⟨p.get, fun x ↦ x⟩, List.nodup_iff_injective_get.mp hp.1.1⟩⟩
    first | exact Or.inl (h.trans sub) | exact Or.inr (Or.inl (h.trans sub)) |
      exact Or.inr (Or.inr (h.trans sub))

section Checker

variable {n : ℕ}

private def position (u v : Fin n) : ℕ := n * u.val + v.val

private theorem position_injective {a b u v : Fin n} (h : position a b = position u v) :
    a = u ∧ b = v := by
  have hmod := congrArg (fun x => x % n) h
  simp only [position, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt v.isLt] at hmod
  have hdiv := congrArg (fun x => x / n) h
  have hpos := Nat.zero_lt_of_lt a.isLt
  simp only [position, Nat.mul_add_div hpos, Nat.div_eq_of_lt b.isLt, Nat.div_eq_of_lt v.isLt,
    Nat.add_zero] at hdiv
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

private theorem position_transpose {a b u v : Fin n} :
    position a b = position u v ↔ position b a = position v u := by
  constructor <;> intro h <;> obtain ⟨rfl, rfl⟩ := position_injective h <;> rfl

private theorem singleBit (i j : ℕ) : ((1 : ℕ) <<< i).testBit j = (i == j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero, beq_iff_eq]
  omega

/-- The raw adjacency row is a short mask indexed by the other endpoint. -/
def rowMask (mask : ℕ) (u : Fin n) : ℕ :=
  (mask >>> (n * u.val)) % (2 ^ n)

theorem rowMask_testBit (mask : ℕ) (u v : Fin n) :
    (rowMask mask u).testBit v.val = mask.testBit (position u v) := by
  simp [rowMask, position, v.isLt]

/-- A symmetric adjacency graph even for an arbitrary packed matrix. -/
def edgeBit (mask : ℕ) (u v : Fin n) : Bool :=
  (u != v) && (mask.testBit (position u v) || mask.testBit (position v u))

theorem edgeBit_of_row (mask : ℕ) {u v : Fin n} (diff : u ≠ v)
    (row : (rowMask mask u).testBit v.val = true) : edgeBit mask u v = true := by
  rw [rowMask_testBit] at row
  simp [edgeBit, diff, row]

def graph (n : ℕ) (mask : ℕ) : SimpleGraph (Fin n) where
  Adj u v := edgeBit mask u v = true
  symm.symm := by
    intro u v hu
    simpa [edgeBit, Bool.or_comm, ne_comm (a := v) (b := u)] using hu
  loopless.irrefl := by simp [edgeBit]

instance (mask : ℕ) : DecidableRel (graph n mask).Adj :=
  fun u v => inferInstanceAs (Decidable (edgeBit mask u v = true))

def addEdge (mask : ℕ) (u v : Fin n) : ℕ :=
  mask ||| (1 <<< position u v) ||| (1 <<< position v u)

def SymmetricMask (n mask : ℕ) : Prop :=
  ∀ u v : Fin n, mask.testBit (position u v) = mask.testBit (position v u)

theorem symmetric_zero (n : ℕ) : SymmetricMask n 0 := by
  intro u v
  simp

theorem addEdge_symmetric {mask : ℕ} (h : SymmetricMask n mask) (u v : Fin n) :
    SymmetricMask n (addEdge mask u v) := by
  intro a b
  have flip (i j : Fin n) :
      (position i j == position a b) = (position j i == position b a) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [beq_iff_eq] using
      (position_transpose : position i j = position a b ↔ _)
  simp only [addEdge, Nat.testBit_or, singleBit, h a b, flip u v, flip v u]
  rw [Bool.or_assoc, Bool.or_assoc, Bool.or_comm (position v u == position b a)]

theorem edgeBit_eq_row (mask : ℕ) (h : SymmetricMask n mask) {u v : Fin n} (diff : u ≠ v) :
    edgeBit mask u v = (rowMask mask u).testBit v.val := by
  simp [edgeBit, diff, rowMask_testBit, h u v]

theorem addEdge_le {mask : ℕ} {Q : SimpleGraph (Fin n)} {u v : Fin n}
    (sub : graph n mask ≤ Q) (edge : Q.Adj u v) : graph n (addEdge mask u v) ≤ Q := by
  intro a b hb
  change edgeBit (addEdge mask u v) a b = true at hb
  simp only [edgeBit, addEdge, Nat.testBit_or, singleBit, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hb
  obtain ⟨different, ((original | added) | flipped) | ((original | added) | flipped)⟩ := hb
  · apply sub
    change edgeBit mask a b = true
    simpa only [edgeBit, Bool.and_eq_true, Bool.or_eq_true] using
      And.intro different (Or.inl (b := mask.testBit (position b a) = true) original)
  · obtain ⟨rfl, rfl⟩ := position_injective added
    exact edge
  · obtain ⟨rfl, rfl⟩ := position_injective flipped
    exact edge.symm
  · apply sub
    change edgeBit mask a b = true
    simpa only [edgeBit, Bool.and_eq_true, Bool.or_eq_true] using
      And.intro different (Or.inr (a := mask.testBit (position a b) = true) original)
  · obtain ⟨rfl, rfl⟩ := position_injective added
    exact edge.symm
  · obtain ⟨rfl, rfl⟩ := position_injective flipped
    exact edge

def degreeBits (mask : ℕ) (v : Fin n) : ℕ :=
  (List.finRange n).countP (edgeBit mask v)

private def degreeRows (mask : ℕ) (v : Fin n) : ℕ :=
  let row := rowMask mask v
  (List.finRange n).countP (fun w => (v != w) && row.testBit w.val)

private theorem degreeRows_eq (mask : ℕ) (h : SymmetricMask n mask) (v : Fin n) :
    degreeRows mask v = degreeBits mask v := by
  change (List.finRange n).countP (fun w =>
    (v != w) && (rowMask mask v).testBit w.val) = (List.finRange n).countP (edgeBit mask v)
  congr 1
  funext w
  by_cases same : v = w
  · simp [same, edgeBit]
  · simp [same, edgeBit_eq_row mask h same]

private theorem degreeBits_eq (mask : ℕ) (v : Fin n) :
    degreeBits mask v = (graph n mask).degree v := by
  have h : ((List.finRange n).filter (edgeBit mask v)).toFinset =
      (graph n mask).neighborFinset v := by
    ext w
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      SimpleGraph.mem_neighborFinset]
    rfl
  rw [degreeBits, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), h,
    SimpleGraph.card_neighborFinset_eq_degree]

def chainBits (mask : ℕ) : List (Fin n) → Bool
  | a :: b :: rest =>
    (a != b) && (rowMask mask a).testBit b.val && chainBits mask (b :: rest)
  | _ => true

private theorem chainBits_sound (mask : ℕ) (p : List (Fin n))
    (checked : chainBits mask p = true) : p.IsChain (graph n mask).Adj := by
  induction p with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      simp only [chainBits, Bool.and_eq_true] at checked
      have diff : a ≠ b := by simpa using checked.1.1
      exact List.isChain_cons_cons.mpr
        ⟨edgeBit_of_row mask diff checked.1.2, ih checked.2⟩

/-- Check a proposed endpoint order, including all its edges. -/
def endpointBits (mask : ℕ) (p : List (Fin n)) : Bool :=
  decide (p.length = n) && decide p.Nodup && chainBits mask p

private theorem endpointBits_sound {mask : ℕ} {i : Fin n} {tail : List (Fin n)}
    (h : endpointBits mask (i :: tail) = true) : HasEndpoint (graph n mask) i := by
  simp only [endpointBits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨tail, h.1.2, h.1.1, chainBits_sound _ _ h.2⟩

def cycleBits (mask : ℕ) (p : List (Fin n)) : Bool :=
  if h : 0 < p.length then
    decide (p.length = 4 ∨ p.length = 8 ∨ p.length = 16) && decide p.Nodup &&
      (List.finRange p.length).all (fun i =>
        edgeBit mask (p.get i) (p.get ⟨(i.val + 1) % p.length, Nat.mod_lt _ h⟩))
  else false

theorem cycleBits_sound {mask : ℕ} {p : List (Fin n)}
    (h : cycleBits mask p = true) :
    cycleGraph 4 ⊑ graph n mask ∨ cycleGraph 8 ⊑ graph n mask ∨
      cycleGraph 16 ⊑ graph n mask := by
  unfold cycleBits at h
  split at h
  next hpos =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, forall_true_left] at h
    have copy (k : ℕ) (hlen : p.length = k + 2) : cycleGraph (k + 2) ⊑ graph n mask := by
      let e : Fin (k + 2) → Fin n := fun i => p.get (Fin.cast hlen.symm i)
      have ei : Function.Injective e :=
        (List.nodup_iff_injective_get.mp h.1.2).comp (Fin.cast_injective _)
      have forwards (i : Fin (k + 2)) : (graph n mask).Adj (e i) (e (i + 1)) := by
        change edgeBit mask (p.get _) (p.get _) = true
        convert h.2 (Fin.cast hlen.symm i) using 3
        apply Fin.ext
        simp [Fin.val_add, hlen]
      refine ⟨⟨⟨e, ?_⟩, ei⟩⟩
      intro a b hab
      rcases cycleGraph_adj.mp hab with hab | hab
      · have eq := sub_eq_iff_eq_add.mp hab
        rw [eq, add_comm (1 : Fin (k + 2))]
        exact (forwards b).symm
      · have eq := sub_eq_iff_eq_add.mp hab
        rw [eq, add_comm (1 : Fin (k + 2))]
        exact forwards a
    rcases h.1.1 with len | len | len
    · exact Or.inl (copy 2 len)
    · exact Or.inr (Or.inl (copy 6 len))
    · exact Or.inr (Or.inr (copy 14 len))
  next => cases h

def HasForbidden {X : Type*} (Q : SimpleGraph X) : Prop :=
  cycleGraph 4 ⊑ Q ∨ cycleGraph 8 ⊑ Q ∨ cycleGraph 16 ⊑ Q

theorem HasForbidden.mono {X : Type*} {A Q : SimpleGraph X}
    (h : HasForbidden A) (sub : A ≤ Q) : HasForbidden Q := by
  have hcopy : A ⊑ Q := ⟨⟨⟨id, fun e ↦ sub e⟩, fun _ _ h ↦ h⟩⟩
  rcases h with h | h | h
  · exact Or.inl (h.trans hcopy)
  · exact Or.inr (Or.inl (h.trans hcopy))
  · exact Or.inr (Or.inr (h.trans hcopy))

/-- An edge can be pruned only with a sound reason that adding it would
produce one of the forbidden cycles. -/
structure BulkPruner (n : ℕ) where
  blocked : ℕ → Fin n → ℕ
  sound : ∀ {mask : ℕ} {u v : Fin n}, (blocked mask u).testBit v.val = true →
    HasForbidden (graph n (addEdge mask u v))

structure Pruner (n : ℕ) where
  rejects : ℕ → Fin n → Fin n → Bool
  sound : ∀ {mask : ℕ} {u v : Fin n}, rejects mask u v = true →
    HasForbidden (graph n (addEdge mask u v))
  bulk : Option (BulkPruner n) := none

/-- Endpoint choices are validated when used by the checker. -/
structure Guidance (n : ℕ) where
  endpoint : ℕ → Option (List (Fin n))
  pruner : Pruner n

def witnessPruner (find : ℕ → Fin n → Fin n → Option (List (Fin n))) : Pruner n where
  rejects mask u v :=
    match find mask u v with
    | none => false
    | some witness => cycleBits (addEdge mask u v) witness
  sound := by
    intro mask u v h
    split at h
    · cases h
    · exact cycleBits_sound h

def rejects (guide : Guidance n) : ℕ → Fin n → Fin n → Bool := guide.pruner.rejects

private theorem rejects_sound (guide : Guidance n) {mask : ℕ} {u v : Fin n}
    (h : rejects guide mask u v = true) : HasForbidden (graph n (addEdge mask u v)) :=
  guide.pruner.sound h

def eligible (guide : Guidance n) (mask : ℕ) (u : Fin n) : List (Fin n) :=
  let known := rowMask mask u
  match guide.pruner.bulk with
  | none => (List.finRange n).filter
      (fun v => (u != v) && ! known.testBit v.val && ! rejects guide mask u v)
  | some bulk =>
    let blocked := bulk.blocked mask u
    (List.finRange n).filter (fun v => (u != v) && ! known.testBit v.val && ! blocked.testBit v.val)

private theorem eligible_nodup (guide : Guidance n) (mask : ℕ) (u : Fin n) :
    (eligible guide mask u).Nodup := by
  unfold eligible
  split <;> exact (List.nodup_finRange n).filter _

def addBatch (guide : Guidance n) (u : Fin n) (mask : ℕ) : List (Fin n) → Option ℕ
  | [] => some mask
  | v :: tail =>
    if rejects guide mask u v then none else addBatch guide u (addEdge mask u v) tail

private theorem addBatch_safe (guide : Guidance n) {Q : SimpleGraph (Fin n)}
    {mask : ℕ} {u : Fin n} (vertices : List (Fin n))
    (nocycle : ¬ HasForbidden Q) (sub : graph n mask ≤ Q)
    (edges : ∀ v ∈ vertices, Q.Adj u v) :
    ∃ next, addBatch guide u mask vertices = some next ∧ graph n next ≤ Q := by
  induction vertices generalizing mask with
  | nil => exact ⟨mask, rfl, sub⟩
  | cons v tail ih =>
    have sub' := addEdge_le sub (edges v (by simp))
    have allowed : rejects guide mask u v = false := by
      cases h : rejects guide mask u v
      · rfl
      · exact (nocycle ((rejects_sound guide h).mono sub')).elim
    obtain ⟨next, hs, ht⟩ := ih sub' (fun v hv ↦ edges v (by simp [hv]))
    exact ⟨next, by simpa [addBatch, allowed] using hs, ht⟩

/-- The first neighbor has already survived the eligibility check. -/
def addNeighborhood (guide : Guidance n) (u : Fin n) (mask : ℕ) :
    List (Fin n) → Option ℕ
  | [] => some mask
  | v :: tail => addBatch guide u (addEdge mask u v) tail

private theorem addNeighborhood_safe (guide : Guidance n) {Q : SimpleGraph (Fin n)}
    {mask : ℕ} {u : Fin n} (vertices : List (Fin n))
    (nocycle : ¬ HasForbidden Q) (sub : graph n mask ≤ Q)
    (edges : ∀ v ∈ vertices, Q.Adj u v) :
    ∃ next, addNeighborhood guide u mask vertices = some next ∧ graph n next ≤ Q := by
  cases vertices with
  | nil => exact ⟨mask, rfl, sub⟩
  | cons v tail =>
    exact addBatch_safe guide tail nocycle (addEdge_le sub (edges v (by simp)))
      (fun w hw ↦ edges w (by simp [hw]))

private theorem addNeighborhood_symmetric (guide : Guidance n) (u : Fin n)
    {mask next : ℕ} (vertices : List (Fin n))
    (sym : SymmetricMask n mask)
    (added : addNeighborhood guide u mask vertices = some next) :
    SymmetricMask n next := by
  have batch (rest : List (Fin n)) {m p : ℕ} (hs : SymmetricMask n m)
      (step : addBatch guide u m rest = some p) : SymmetricMask n p := by
    induction rest generalizing m with
    | nil =>
      simp [addBatch] at step
      rwa [← step]
    | cons v rest ih =>
      unfold addBatch at step
      split at step
      · cases step
      · exact ih (addEdge_symmetric hs u v) step
  cases vertices with
  | nil =>
    simp [addNeighborhood] at added
    rwa [← added]
  | cons v rest => exact batch rest (addEdge_symmetric sym u v) added

def target (u : Fin n) : ℕ := if u.val = 0 then 2 else 3

private def setBits (n bits : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => bits.testBit i.val

/-- Subtract one unit per set bit, stopping as soon as the deficit is zero. -/
def missingBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | need + 1, bits =>
    if bits = 0 then need + 1 else missingBits need (bits % (1 <<< bits.log2))

private theorem missingBits_eq (n need bits : ℕ) (bound : bits < 2^n) :
    missingBits need bits = need - (setBits n bits).card := by
  induction need generalizing bits with
  | zero => simp [missingBits]
  | succ need ih =>
    by_cases empty : bits = 0
    · subst bits
      simp [missingBits, setBits]
    · let i : Fin n := ⟨bits.log2, (Nat.log2_lt empty).2 bound⟩
      have hi : i ∈ setBits n bits := by simpa [i, setBits] using Nat.testBit_log2 empty
      have cut : setBits n (bits % (1 <<< bits.log2)) = (setBits n bits).erase i := by
        ext j
        simp only [setBits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Nat.one_shiftLeft, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨lt, found⟩
          exact ⟨fun eq => (show j.val ≠ i.val from Nat.ne_of_lt lt) (congrArg Fin.val eq), found⟩
        · rintro ⟨diff, found⟩
          have le := (Nat.le_log2 empty).2 (Nat.ge_two_pow_of_testBit found)
          exact ⟨lt_of_le_of_ne le (fun eq => diff (Fin.ext eq)), found⟩
      have small := (Nat.mod_le bits (1 <<< bits.log2)).trans_lt bound
      have card := Finset.card_erase_add_one hi
      simp only [missingBits, if_neg empty, ih _ small, cut]
      omega

/-- Include a possible diagonal bit in the budget to omit loops from the degree. -/
def rowDeficit (mask : ℕ) (u : Fin n) : ℕ :=
  let row := rowMask mask u
  missingBits (target u + (if row.testBit u.val then 1 else 0)) row

private theorem rowDeficit_eq (mask : ℕ) (sym : SymmetricMask n mask) (u : Fin n) :
    rowDeficit mask u = target u - (graph n mask).degree u := by
  let row := rowMask mask u
  have bound : row < 2^n := Nat.mod_lt _ (by positivity)
  have neigh : (setBits n row).erase u = (graph n mask).neighborFinset u := by
    ext v
    by_cases eq : u = v
    · subst v
      simp
    · simp only [Finset.mem_erase, setBits, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      change (_ ∧ _) ↔ edgeBit mask u v = true
      rw [edgeBit_eq_row mask sym eq]
      simp [Ne.symm eq, row]
  have card := congrArg Finset.card neigh
  rw [SimpleGraph.card_neighborFinset_eq_degree] at card
  unfold rowDeficit
  rw [missingBits_eq n _ _ bound]
  change target u + (if row.testBit u.val then 1 else 0) -
    (setBits n row).card = target u - (graph n mask).degree u
  cases bit : row.testBit u.val with
  | true =>
    have mem : u ∈ setBits n row := by simp [setBits, bit]
    have := Finset.card_erase_add_one mem
    simp only [if_true]
    omega
  | false =>
    have absent : u ∉ setBits n row := by simp [setBits, bit]
    rw [Finset.erase_eq_of_notMem absent] at card
    simp [card]

def refute (guide : Guidance n) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, mask =>
    match guide.endpoint mask with
    | some (u :: tail) =>
      let deficit := target u - degreeBits mask u
      endpointBits mask (u :: tail) && decide (0 < deficit) &&
        ((eligible guide mask u).sublistsLen deficit).all (fun vertices =>
          match addNeighborhood guide u mask vertices with
          | none => true
          | some next => refute guide fuel next)
    | _ => false

private theorem realized_group {mask : ℕ} {Q : SimpleGraph (Fin n)}
    [DecidableRel Q.Adj] {u : Fin n}
    (sub : graph n mask ≤ Q)
    (degrees : ∀ v, HasEndpoint Q v → target v ≤ Q.degree v)
    (endp : HasEndpoint (graph n mask) u)
    (candidates : List (Fin n)) (nodup : candidates.Nodup)
    (covers : ∀ v, Q.Adj u v → ¬ (graph n mask).Adj u v → v ∈ candidates) :
    ∃ group ∈ candidates.sublistsLen (target u - degreeBits mask u),
      ∀ v ∈ group, Q.Adj u v := by
  let mark : Fin n := ⟨0, Nat.zero_lt_of_lt u.isLt⟩
  have mark_eq (v : Fin n) : v = mark ↔ v.val = 0 :=
    ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
  obtain ⟨W, hcard, hW⟩ := forced_neighbors (v := u) (mark := mark)
    (graph n mask) Q sub endp (fun v hv ↦ by simpa [target, mark_eq] using degrees v hv)
  have len : W.card = target u - degreeBits mask u := by
    simpa [target, mark_eq, degreeBits_eq] using hcard
  let group := candidates.filter (fun x ↦ decide (x ∈ W))
  have group_set : group.toFinset = W := by
    ext w
    simp only [group, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h ↦ ⟨covers w (hW w h).1 (hW w h).2, h⟩⟩
  have group_length : group.length = W.card := by
    have hnod : group.Nodup := nodup.filter _
    rw [← List.toFinset_card_of_nodup hnod, group_set]
  refine ⟨group, List.mem_sublistsLen.mpr ⟨List.filter_sublist, group_length.trans len⟩,
    fun v hv ↦ ?_⟩
  have hmem : v ∈ group.toFinset := List.mem_toFinset.mpr hv
  rw [group_set] at hmem
  exact (hW v hmem).1

private theorem realized_child (guide : Guidance n) {mask : ℕ}
    {Q : SimpleGraph (Fin n)} [DecidableRel Q.Adj] {u : Fin n}
    (nocycle : ¬ HasForbidden Q) (sub : graph n mask ≤ Q)
    (degrees : ∀ v, HasEndpoint Q v → target v ≤ Q.degree v)
    (endp : HasEndpoint (graph n mask) u) :
    ∃ group ∈ (eligible guide mask u).sublistsLen (target u - degreeBits mask u),
      ∃ next, addNeighborhood guide u mask group = some next ∧ graph n next ≤ Q := by
  have all_allowed (v : Fin n) (edge : Q.Adj u v) (missing : ¬ (graph n mask).Adj u v) :
      v ∈ eligible guide mask u := by
    have missing' : (rowMask mask u).testBit v.val = false := by
      cases h : (rowMask mask u).testBit v.val
      · rfl
      · exact (missing (edgeBit_of_row mask edge.ne h)).elim
    cases bulk : guide.pruner.bulk with
    | none =>
      have ok : rejects guide mask u v = false := by
        cases h : rejects guide mask u v
        · rfl
        · exact (nocycle ((rejects_sound guide h).mono (addEdge_le sub edge))).elim
      simp [eligible, bulk, edge.ne, missing', ok]
    | some pruner =>
      have ok : (pruner.blocked mask u).testBit v.val = false := by
        cases h : (pruner.blocked mask u).testBit v.val
        · rfl
        · exact (nocycle ((pruner.sound h).mono (addEdge_le sub edge))).elim
      simp [eligible, bulk, edge.ne, missing', ok]
  obtain ⟨group, group_member, edges⟩ := realized_group sub degrees endp _
    (eligible_nodup guide mask u) all_allowed
  obtain ⟨next, added, sub'⟩ := addNeighborhood_safe guide group nocycle sub edges
  exact ⟨group, group_member, next, added, sub'⟩

theorem refute_sound (guide : Guidance n) (fuel : ℕ) {mask : ℕ}
    (yes : refute guide fuel mask = true) (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj]
    (sub : graph n mask ≤ Q) (degrees : ∀ u, HasEndpoint Q u → target u ≤ Q.degree u) :
    HasForbidden Q := by
  induction fuel generalizing mask with
  | zero => simp [refute] at yes
  | succ fuel ih =>
    by_contra nocycle
    cases eq : guide.endpoint mask with
    | none => simp [refute, eq] at yes
    | some path =>
      cases path with
      | nil => simp [refute, eq] at yes
      | cons u tail =>
        simp only [refute, eq] at yes
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at yes
        have endp := endpointBits_sound yes.1.1
        obtain ⟨group, group_member, next, added, sub'⟩ :=
          realized_child guide nocycle sub degrees endp
        have child := yes.2 group group_member
        rw [added] at child
        exact nocycle (ih child sub')

def initialMask (n : ℕ) : ℕ :=
  (List.finRange n).foldl (fun mask i ↦
    if h : i.val + 1 < n then addEdge mask i ⟨i.val + 1, h⟩ else mask) 0

theorem initialMask_symmetric (n : ℕ) : SymmetricMask n (initialMask n) := by
  unfold initialMask
  have general (labels : List (Fin n)) : ∀ m, SymmetricMask n m →
      SymmetricMask n (labels.foldl (fun mask i ↦
        if h : i.val + 1 < n then addEdge mask i ⟨i.val + 1, h⟩ else mask) m) := by
    induction labels with
    | nil => exact fun _ h => h
    | cons i rest ih =>
      intro m sub
      rw [List.foldl_cons]
      split
      · exact ih _ (addEdge_symmetric sub _ _)
      · exact ih _ sub
  exact general _ _ (symmetric_zero n)

theorem initialMask_le {Q : SimpleGraph (Fin n)}
    (chain : (List.finRange n).IsChain Q.Adj) : graph n (initialMask n) ≤ Q := by
  have step (i : Fin n) (h : i.val + 1 < n) : Q.Adj i ⟨i.val + 1, h⟩ := by
    have edge := (List.isChain_iff_getElem.mp chain) i.val (by simpa using h)
    simpa using edge
  unfold initialMask
  have general (labels : List (Fin n)) : ∀ m, graph n m ≤ Q →
      graph n (labels.foldl (fun mask i ↦
        if h : i.val + 1 < n then addEdge mask i ⟨i.val + 1, h⟩ else mask) m) ≤ Q := by
    induction labels with
    | nil => exact fun _ h => h
    | cons i rest ih =>
      intro m sub
      rw [List.foldl_cons]
      split
      · rename_i h
        exact ih _ (addEdge_le sub (step i h))
      · exact ih _ sub
  apply general
  intro a b h
  simp [graph, edgeBit] at h

/-- Fuel bounds the search depth. It has no effect on the soundness of a
successful check. -/
theorem finiteClaim_of_refute (cap : ℕ) (guide : (n : ℕ) → Guidance n) (fuel : ℕ → ℕ)
    (checked : ∀ n, 0 < n → n ≤ cap → refute (guide n) (fuel n) (initialMask n) = true) :
    FiniteClaim cap := by
  intro n hpos hle Q _ chain degrees
  exact refute_sound (guide n) (fuel n) (checked n hpos hle) Q (initialMask_le chain) degrees

private def rowLabels (n : ℕ) : ℕ → ℕ → List (Fin n)
  | 0, _ => []
  | fuel + 1, bits =>
    if bits = 0 then [] else
      let position := Nat.log2 (bits ^^^ (bits - 1))
      let more := rowLabels n fuel (bits &&& (bits - 1))
      if valid : position < n then
        if bits.testBit position then ⟨position, valid⟩ :: more else more
      else more

private theorem rowLabels_sound (fuel bits : ℕ) {v : Fin n}
    (mem : v ∈ rowLabels n fuel bits) : bits.testBit v.val = true := by
  induction fuel generalizing bits with
  | zero => simp [rowLabels] at mem
  | succ fuel ih =>
    have from_tail (h : v ∈ rowLabels n fuel (bits &&& (bits - 1))) :
        bits.testBit v.val = true := by
      have found := ih _ h
      simp only [Nat.testBit_and, Bool.and_eq_true] at found
      exact found.1
    simp only [rowLabels] at mem
    split at mem
    · simp at mem
    · split at mem
      · split at mem
        next test =>
          rcases List.mem_cons.mp mem with a | rest
          · subst v
            exact test
          · exact from_tail rest
        next => exact from_tail mem
      · exact from_tail mem

/-- Construct the list of neighbors by taking one set bit at a time. -/
def rowNeighbors (mask : ℕ) (u : Fin n) : List (Fin n) :=
  (rowLabels n n (rowMask mask u)).filter (fun v => u != v)

theorem rowNeighbors_sound {mask : ℕ} {u v : Fin n}
    (mem : v ∈ rowNeighbors mask u) : (graph n mask).Adj u v := by
  simp only [rowNeighbors, List.mem_filter] at mem
  have different : u ≠ v := by simpa using mem.2
  exact edgeBit_of_row mask different (rowLabels_sound _ _ mem.1)

/-- Depth-first search for a witness that an edge closes a forbidden cycle.
The final checker independently validates any list the search returns. -/
private def findClosingPath (rows : Array (List (Fin n))) (finish : Fin n) :
    ℕ → Fin n → ℕ → List (Fin n) → Option (List (Fin n))
  | fuel, u, used, path =>
    if u == finish then
      if fuel == 12 || fuel == 8 || fuel == 0 then some path else none
    else
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        rows[u.val]!.findSome? (fun v =>
          if used.testBit v.val then none
          else findClosingPath rows finish fuel' v (used ||| (1 <<< v.val)) (v :: path))

private def candidateRows (n mask : ℕ) : Array (List (Fin n)) :=
  Array.ofFn (rowNeighbors (n := n) mask)

def closingPath (mask : ℕ) (u v : Fin n) : Option (List (Fin n)) :=
  let low := min u.val v.val
  let high := max u.val v.val
  let dist := high - low
  if dist == 3 || dist == 7 || dist == 15 then
    some ((List.finRange n).filter (fun j => low ≤ j.val && j.val ≤ high))
  else
    findClosingPath (candidateRows n mask) v 15 u (1 <<< u.val) [u]

private def rotateHead (mask : ℕ) (p : List (Fin n)) : List (List (Fin n)) :=
  match p with
  | [] => []
  | u :: _ =>
    let row := rowMask mask u
    ((List.range p.length).drop 2).filterMap (fun i =>
      (p[i]?).bind (fun v =>
        if row.testBit v.val then some ((p.take i).reverse ++ p.drop i) else none))

private def oriented (p : List (Fin n)) : List (Fin n) :=
  match p.head?, p.getLast? with
  | some u, some v => if u.val ≤ v.val then p else p.reverse
  | _, _ => p

private def remember (p : List (Fin n)) (found : List (List (Fin n))) : List (List (Fin n)) :=
  if found.any (fun other => other.head? == p.head?) then found else p :: found

private def findRotations (mask stopAfter : ℕ) :
    ℕ → List (List (Fin n)) → List (List (Fin n)) → List (List (Fin n)) →
      List (List (Fin n))
  | 0, _, _, found => found.reverse
  | _ + 1, [], _, found => found.reverse
  | fuel + 1, p :: pending, seen, found =>
    let found := remember p.reverse (remember p found)
    if stopAfter ≤ found.length then found.reverse else
      let extend := (rotateHead mask p ++ rotateHead mask p.reverse).foldl
        (fun (pending, seen) q =>
          let q := oriented q
          if seen.contains q then (pending, seen) else (pending ++ [q], q :: seen))
        (pending, seen)
      findRotations mask stopAfter fuel extend.1 extend.2 found

def endpointChoices (n mask : ℕ) (rotationFuel : ℕ) : List (List (Fin n)) :=
  let p := List.finRange n
  findRotations mask n rotationFuel [p] [p] []

private def endpointAt (n mask rotationFuel choice : ℕ) : Option (List (Fin n)) :=
  let p := List.finRange n
  (findRotations mask (choice + 1) rotationFuel [p] [p] [])[choice]?

private def greedyEndpoint (mask : ℕ) :
    List (List (Fin n)) → Option (ℕ × List (Fin n)) → Option (List (Fin n))
  | [], best => best.map Prod.snd
  | [] :: rest, best => greedyEndpoint mask rest best
  | (u :: tail) :: rest, best =>
    let need := target u - degreeBits mask u
    if need == 0 then greedyEndpoint mask rest best else
      let options := (eligible ⟨fun _ => none, witnessPruner closingPath⟩ mask u).length
      let score := options.choose need
      if score == 0 then some (u :: tail) else
        match best with
        | none => greedyEndpoint mask rest (some (score, u :: tail))
        | some old =>
          greedyEndpoint mask rest (some (if score < old.1 then (score, u :: tail) else old))

def rotationGuide (n rotationFuel : ℕ) : Guidance n :=
  ⟨fun mask => greedyEndpoint mask (endpointChoices n mask rotationFuel) none, witnessPruner closingPath⟩

/-- A packed stream of endpoint choices. Each block stores its length followed
by its bits, with the lowest five bits containing the first choice. -/
abbrev Trace := List (ℕ × ℕ)

private def readToken (base : ℕ) : Trace → Option (ℕ × Trace)
  | [] => none
  | (0, _) :: tail => readToken base tail
  | (1, bits) :: tail => some (bits % base, tail)
  | (k + 2, bits) :: tail => some (bits % base, (k + 1, bits / base) :: tail)

private def readTrace := readToken 32

private def runChildren (guide : Guidance n) (u : Fin n) (mask : ℕ)
    (visit : ℕ → Trace → Option Trace) : List (List (Fin n)) → Trace → Option Trace
  | [], trace => some trace
  | group :: rest, trace =>
    match addNeighborhood guide u mask group with
    | none => runChildren guide u mask visit rest trace
    | some next =>
      match visit next trace with
      | none => none
      | some remaining => runChildren guide u mask visit rest remaining

private theorem runChildren_success (guide : Guidance n) (u : Fin n) (mask : ℕ)
    (visit : ℕ → Trace → Option Trace) {groups : List (List (Fin n))}
    {trace rest : Trace} (ok : runChildren guide u mask visit groups trace = some rest)
    {group : List (Fin n)} (mem : group ∈ groups) {next : ℕ}
    (added : addNeighborhood guide u mask group = some next) :
    ∃ before after, visit next before = some after := by
  induction groups generalizing trace with
  | nil => simp at mem
  | cons first tail ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · simp only [runChildren, added] at ok
      cases h : visit next trace with
      | none => simp [h] at ok
      | some after => exact ⟨trace, after, h⟩
    · simp only [runChildren] at ok
      cases h : addNeighborhood guide u mask first with
      | none => exact ih (by simpa [h] using ok) mem
      | some m =>
        cases run : visit m trace with
        | none => simp [h, run] at ok
        | some after => exact ih (by simpa [h, run] using ok) mem

def refuteTrace (n rotationFuel : ℕ) (pruner : Pruner n) : ℕ → ℕ → Trace → Option Trace
  | 0, _, _ => none
  | fuel + 1, mask, trace =>
    match readTrace trace with
    | none => none
    | some (choice, trace) =>
      match endpointAt n mask rotationFuel choice with
      | some (u :: tail) =>
        let deficit := target u - degreeRows mask u
        if endpointBits mask (u :: tail) && decide (0 < deficit) then
          let guide : Guidance n := ⟨fun _ => none, pruner⟩
          runChildren guide u mask (refuteTrace n rotationFuel pruner fuel)
            ((eligible guide mask u).sublistsLen deficit) trace
        else none
      | _ => none

theorem refuteTrace_sound (pruner : Pruner n) (rotationFuel fuel : ℕ) {mask : ℕ} {trace rest : Trace}
    (yes : refuteTrace n rotationFuel pruner fuel mask trace = some rest)
    (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj]
    (sym : SymmetricMask n mask) (sub : graph n mask ≤ Q)
    (degrees : ∀ u, HasEndpoint Q u → target u ≤ Q.degree u) :
    HasForbidden Q := by
  induction fuel generalizing mask trace rest with
  | zero => simp [refuteTrace] at yes
  | succ fuel ih =>
    by_contra nocycle
    cases r : readTrace trace with
    | none => simp [refuteTrace, r] at yes
    | some next =>
      obtain ⟨choice, input⟩ := next
      cases e : endpointAt n mask rotationFuel choice with
      | none => simp [refuteTrace, r, e] at yes
      | some path =>
        cases path with
        | nil => simp [refuteTrace, r, e] at yes
        | cons u tail =>
          simp only [refuteTrace, r, e] at yes
          rw [degreeRows_eq mask sym u] at yes
          split at yes
          next test =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at test
            have endp := endpointBits_sound test.1
            let guide : Guidance n := ⟨fun _ => none, pruner⟩
            obtain ⟨group, mem, next, added, sub'⟩ := realized_child guide nocycle sub degrees endp
            obtain ⟨before, after, ok⟩ := runChildren_success guide u mask
              (refuteTrace n rotationFuel pruner fuel) yes mem added
            exact nocycle (ih ok (addNeighborhood_symmetric guide u group sym added) sub')
          next => cases yes

def checkTraceWith (n : ℕ) (pruner : Pruner n) (trace : Trace) : Bool :=
  match refuteTrace n 100 pruner (n*n+1) (initialMask n) trace with
  | some [] => true
  | _ => false

def checkTrace (n : ℕ) (trace : Trace) : Bool :=
  checkTraceWith n (witnessPruner closingPath) trace

theorem finiteClaim_of_traces (cap : ℕ) (pruner : (n : ℕ) → Pruner n)
    (traces : ℕ → Trace)
    (checks : ∀ n, 0 < n → n ≤ cap → checkTraceWith n (pruner n) (traces n) = true) :
    FiniteClaim cap := by
  intro n pos bound Q _ chain degrees
  have checked := checks n pos bound
  unfold checkTraceWith at checked
  split at checked
  next eq =>
    exact refuteTrace_sound (pruner n) 100 (n*n+1) eq Q (initialMask_symmetric n)
      (initialMask_le chain) degrees
  next => cases checked

/-- A collector may stop at the supplied mask of wanted forbidden endpoints.
The soundness condition still applies to each endpoint it reports. -/
structure NeededPruner (n : ℕ) where
  collect : ℕ → Fin n → ℕ → ℕ
  sound : ∀ {mask : ℕ} {u v : Fin n} {need : ℕ},
    (collect mask u need).testBit v.val = true → HasForbidden (graph n (addEdge mask u v))
  pair : Pruner n

/-- Node tokens contain a five-bit endpoint choice followed by the blocked
mask. Each candidate group of two or more vertices has a one-bit child token. -/
structure ProgramTrace (α : Type) where
  nodes : α
  children : Trace

abbrev GuidedTrace := ProgramTrace Trace

private def offered (mask : ℕ) (u : Fin n) (blocked : ℕ) : List (Fin n) :=
  let known := rowMask mask u
  (List.finRange n).filter (fun v => (u != v) && ! known.testBit v.val && ! blocked.testBit v.val)

private def addAll (u : Fin n) (mask : ℕ) : List (Fin n) → ℕ
  | [] => mask
  | v :: rest => addAll u (addEdge mask u v) rest

private theorem addAll_le (group : List (Fin n)) {Q : SimpleGraph (Fin n)}
    {u : Fin n} {mask : ℕ} (sub : graph n mask ≤ Q)
    (edges : ∀ v ∈ group, Q.Adj u v) : graph n (addAll u mask group) ≤ Q := by
  induction group generalizing mask with
  | nil => exact sub
  | cons v rest ih =>
    exact ih (addEdge_le sub (edges v (by simp))) (fun w h ↦ edges w (by simp [h]))

private theorem addAll_symmetric (group : List (Fin n)) (u : Fin n)
    {mask : ℕ} (sym : SymmetricMask n mask) : SymmetricMask n (addAll u mask group) := by
  induction group generalizing mask with
  | nil => exact sym
  | cons v rest ih => exact ih (addEdge_symmetric sym u v)

private def childStep (guide : Guidance n) (u : Fin n) (mask : ℕ)
    (group : List (Fin n)) (trace : ProgramTrace α) : Option (Option ℕ × ProgramTrace α) :=
  if group.length ≤ 1 then some (some (addAll u mask group), trace) else
    match readToken 2 trace.children with
    | none => none
    | some (flag, tail) =>
      let trace := {trace with children := tail}
      if flag = 0 then some (some (addAll u mask group), trace)
      else if (addNeighborhood guide u mask group).isNone then some (none, trace)
      else none

private theorem childStep_realizes (guide : Guidance n) (u : Fin n) (mask : ℕ)
    (group : List (Fin n)) {Q : SimpleGraph (Fin n)}
    (nocycle : ¬ HasForbidden Q) (sub : graph n mask ≤ Q)
    (edges : ∀ v ∈ group, Q.Adj u v)
    {trace rest : ProgramTrace α} {child : Option ℕ}
    (checked : childStep guide u mask group trace = some (child, rest)) :
    child = some (addAll u mask group) := by
  unfold childStep at checked
  split at checked
  · exact (congrArg Prod.fst (Option.some.inj checked)).symm
  · cases e : readToken 2 trace.children with
    | none => simp [e] at checked
    | some data =>
      obtain ⟨flag, tail⟩ := data
      simp only [e] at checked
      split at checked
      · exact (congrArg Prod.fst (Option.some.inj checked)).symm
      · obtain ⟨next, ok, _⟩ := addNeighborhood_safe guide group nocycle sub edges
        simp [ok] at checked

private def runGuidedChildren
    (advance : List (Fin n) → ProgramTrace α → Option (Option ℕ × ProgramTrace α))
    (visit : ℕ → ProgramTrace α → Option (ProgramTrace α)) :
    List (List (Fin n)) → ProgramTrace α → Option (ProgramTrace α)
  | [], trace => some trace
  | group :: rest, trace =>
    match advance group trace with
    | none => none
    | some (none, trace) => runGuidedChildren advance visit rest trace
    | some (some next, trace) =>
      match visit next trace with
      | none => none
      | some remaining => runGuidedChildren advance visit rest remaining

private theorem runGuidedChildren_success
    (advance : List (Fin n) → ProgramTrace α → Option (Option ℕ × ProgramTrace α))
    (visit : ℕ → ProgramTrace α → Option (ProgramTrace α)) {groups : List (List (Fin n))}
    {trace rest : ProgramTrace α} (ok : runGuidedChildren advance visit groups trace = some rest)
    {group : List (Fin n)} (mem : group ∈ groups) {next : ℕ}
    (realizes : ∀ before child after, advance group before = some (child, after) →
      child = some next) :
    ∃ before after, visit next before = some after := by
  induction groups generalizing trace with
  | nil => simp at mem
  | cons first tail ih =>
    simp only [runGuidedChildren] at ok
    rcases List.mem_cons.mp mem with rfl | mem
    · cases h : advance group trace with
      | none => simp [h] at ok
      | some data =>
        obtain ⟨child, remaining⟩ := data
        have equal := realizes trace child remaining h
        subst child
        cases v : visit next remaining with
        | none => simp [h, v] at ok
        | some after => exact ⟨remaining, after, v⟩
    · cases h : advance first trace with
      | none => simp [h] at ok
      | some data =>
        obtain ⟨child, remaining⟩ := data
        cases child with
        | none => exact ih (by simpa [h] using ok) mem
        | some m =>
          cases v : visit m remaining with
          | none => simp [h, v] at ok
          | some after => exact ih (by simpa [h, v] using ok) mem

def refuteGuidedTrace (n : ℕ) (pruner : NeededPruner n) :
    ℕ → ℕ → GuidedTrace → Option GuidedTrace
  | 0, _, _ => none
  | fuel + 1, mask, trace =>
    match readToken (2 ^ (n + 5)) trace.nodes with
    | none => none
    | some (token, nodes) =>
      match endpointAt n mask 100 (token % 32) with
      | some (u :: tail) =>
        let blocked := token / 32
        let deficit := target u - degreeRows mask u
        let hits := pruner.collect mask u blocked
        if endpointBits mask (u :: tail) && decide (0 < deficit) &&
            ((hits &&& blocked) == blocked) then
          let guide : Guidance n := ⟨fun _ => none, pruner.pair⟩
          runGuidedChildren (childStep guide u mask) (refuteGuidedTrace n pruner fuel)
            ((offered mask u blocked).sublistsLen deficit) {trace with nodes := nodes}
        else none
      | _ => none

theorem refuteGuidedTrace_sound (pruner : NeededPruner n) (fuel : ℕ)
    {mask : ℕ} {trace rest : GuidedTrace}
    (yes : refuteGuidedTrace n pruner fuel mask trace = some rest)
    (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj]
    (sym : SymmetricMask n mask) (sub : graph n mask ≤ Q)
    (degrees : ∀ u, HasEndpoint Q u → target u ≤ Q.degree u) : HasForbidden Q := by
  induction fuel generalizing mask trace rest with
  | zero => simp [refuteGuidedTrace] at yes
  | succ fuel ih =>
    by_contra nocycle
    cases r : readToken (2 ^ (n + 5)) trace.nodes with
    | none => simp [refuteGuidedTrace, r] at yes
    | some next =>
      obtain ⟨token, nodes⟩ := next
      cases e : endpointAt n mask 100 (token % 32) with
      | none => simp [refuteGuidedTrace, r, e] at yes
      | some path =>
        cases path with
        | nil => simp [refuteGuidedTrace, r, e] at yes
        | cons u tail =>
          simp only [refuteGuidedTrace, r, e] at yes
          rw [degreeRows_eq mask sym u] at yes
          split at yes
          next test =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at test
            have endp := endpointBits_sound test.1.1
            let blocked := token / 32
            have covers (v : Fin n) (edge : Q.Adj u v) (missing : ¬ (graph n mask).Adj u v) :
                v ∈ offered mask u blocked := by
              have known' : (rowMask mask u).testBit v.val = false := by
                cases h : (rowMask mask u).testBit v.val
                · rfl
                · exact (missing (edgeBit_of_row mask edge.ne h)).elim
              have allowed : blocked.testBit v.val = false := by
                cases h : blocked.testBit v.val
                · rfl
                · have hit := congrArg (fun m : ℕ => m.testBit v.val) test.2
                  change (pruner.collect mask u blocked &&& blocked).testBit v.val =
                    blocked.testBit v.val at hit
                  have hit' : (pruner.collect mask u blocked).testBit v.val = true := by
                    simpa only [Nat.testBit_and, h, Bool.and_true] using hit
                  exact (nocycle ((pruner.sound hit').mono (addEdge_le sub edge))).elim
              simp [offered, edge.ne, known', allowed]
            have nodup : (offered mask u blocked).Nodup := (List.nodup_finRange n).filter _
            obtain ⟨group, mem, edges⟩ := realized_group sub degrees endp _ nodup covers
            let guide : Guidance n := ⟨fun _ => none, pruner.pair⟩
            obtain ⟨before, after, checked⟩ := runGuidedChildren_success
              (childStep guide u mask) (refuteGuidedTrace n pruner fuel) yes mem
              (fun _ _ _ ok => childStep_realizes guide u mask group nocycle sub edges ok)
            exact nocycle (ih checked (addAll_symmetric group u sym) (addAll_le group sub edges))
          next => cases yes

def checkGuidedTrace (n : ℕ) (pruner : NeededPruner n) (trace : GuidedTrace) : Bool :=
  match refuteGuidedTrace n pruner (n*n+1) (initialMask n) trace with
  | some ⟨[], []⟩ => true
  | _ => false

theorem finiteClaim_of_guidedTraces (cap : ℕ) (pruner : (n : ℕ) → NeededPruner n)
    (traces : ℕ → GuidedTrace)
    (checks : ∀ n, 0 < n → n ≤ cap → checkGuidedTrace n (pruner n) (traces n) = true) :
    FiniteClaim cap := by
  intro n pos bound Q _ chain degrees
  have checked := checks n pos bound
  unfold checkGuidedTrace at checked
  split at checked
  next eq =>
    exact refuteGuidedTrace_sound (pruner n) (n*n+1) eq Q (initialMask_symmetric n)
      (initialMask_le chain) degrees
  next => cases checked

/-- Execute a program that certifies some forbidden extensions of a known
ordered path. The data may omit extensions, which must then be explored. -/
structure ProgramPruner (n : ℕ) where
  collect : ℕ → Fin n → ℕ → ℕ
  sound : ∀ {mask : ℕ} {u v : Fin n} {program : ℕ},
    (List.finRange n).IsChain (graph n mask).Adj →
    (collect mask u program).testBit v.val = true → HasForbidden (graph n (addEdge mask u v))
  pair : Pruner n

def readDebugProgram : List ℕ → Option (ℕ × ℕ × List ℕ)
  | endpoint :: program :: tail => some (endpoint, program, tail)
  | _ => none

def readPackedProgram (base : ℕ) (stream : Trace) : Option (ℕ × ℕ × Trace) :=
  match readToken base stream with
  | none => none
  | some (value, tail) => some (value % 32, value / 32, tail)

private theorem addAll_contains (u : Fin n) (group : List (Fin n)) (mask : ℕ) :
    graph n mask ≤ graph n (addAll u mask group) := by
  induction group generalizing mask with
  | nil => exact le_rfl
  | cons v rest ih =>
    have step : graph n mask ≤ graph n (addEdge mask u v) := by
      intro a b h
      change edgeBit mask a b = true at h
      change edgeBit (addEdge mask u v) a b = true
      simp only [edgeBit, addEdge, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      tauto
    exact step.trans (ih _)

def defaultEndpoint (n mask choice : ℕ) : Option (List (Fin n)) :=
  endpointAt n mask 100 choice

/-- A decoder may certify its chosen endpoint directly from the base-path invariant. -/
structure EndpointOracle (n : ℕ) where
  get : ℕ → ℕ → Option (Fin n)
  sound : ∀ {mask code : ℕ} {u : Fin n},
    (List.finRange n).IsChain (graph n mask).Adj →
    get mask code = some u → HasEndpoint (graph n mask) u

/-- A decoder supplying a whole vertex list uses the general path validator. -/
def checkedEndpoint (endpoint : ℕ → ℕ → Option (List (Fin n))) : EndpointOracle n where
  get mask code := do
    let u :: tail ← endpoint mask code | none
    if endpointBits mask (u :: tail) then some u else none
  sound := by
    intro mask code u _ done
    cases e : endpoint mask code with
    | none => simp [e] at done
    | some p =>
      cases p with
      | nil => simp [e] at done
      | cons v tail =>
        simp only [e] at done
        change (if endpointBits mask (v :: tail) then some v else none) = some u at done
        split at done
        next ok => cases done; exact endpointBits_sound ok
        next => cases done

instance : Coe (ℕ → ℕ → Option (List (Fin n))) (EndpointOracle n) := ⟨checkedEndpoint⟩

def runCertifiedProgramStep (n : ℕ) (pruner : ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α)) (endpoint : EndpointOracle n)
    (visit : ℕ → ProgramTrace α → Option (ProgramTrace α))
    (mask : ℕ) (trace : ProgramTrace α) : Option (ProgramTrace α) :=
  match read trace.nodes with
  | none => none
  | some (choice, program, nodes) =>
    match endpoint.get mask choice with
    | none => none
    | some u =>
      let deficit := rowDeficit mask u
      if 0 < deficit then
        let blocked := pruner.collect mask u program
        let guide : Guidance n := ⟨fun _ => none, pruner.pair⟩
        runGuidedChildren (childStep guide u mask) visit
          ((offered mask u blocked).sublistsLen deficit) {trace with nodes := nodes}
      else none

theorem runCertifiedProgramStep_sound (pruner : ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α))
    (endpoint : EndpointOracle n)
    (visit : ℕ → ProgramTrace α → Option (ProgramTrace α))
    {mask : ℕ} {trace rest : ProgramTrace α}
    (yes : runCertifiedProgramStep n pruner read endpoint visit mask trace = some rest)
    (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj]
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (sym : SymmetricMask n mask) (sub : graph n mask ≤ Q)
    (degrees : ∀ u, HasEndpoint Q u → target u ≤ Q.degree u)
    (visit_sound : ∀ {m : ℕ} {before after : ProgramTrace α}, visit m before = some after →
      (List.finRange n).IsChain (graph n m).Adj → SymmetricMask n m → graph n m ≤ Q →
      HasForbidden Q) : HasForbidden Q := by
  by_contra nocycle
  cases r : read trace.nodes with
  | none => simp [runCertifiedProgramStep, r] at yes
  | some data =>
    obtain ⟨choice, program, nodes⟩ := data
    cases e : endpoint.get mask choice with
    | none => simp [runCertifiedProgramStep, r, e] at yes
    | some u =>
      simp only [runCertifiedProgramStep, r, e] at yes
      change (if 0 < rowDeficit mask u then _ else none) = some rest at yes
      rw [rowDeficit_eq mask sym u, ← degreeBits_eq mask u] at yes
      split at yes
      next test =>
        have endp := endpoint.sound base e
        let blocked := pruner.collect mask u program
        have covers (v : Fin n) (edge : Q.Adj u v) (missing : ¬ (graph n mask).Adj u v) :
            v ∈ offered mask u blocked := by
          have known' : (rowMask mask u).testBit v.val = false := by
            cases h : (rowMask mask u).testBit v.val
            · rfl
            · exact (missing (edgeBit_of_row mask edge.ne h)).elim
          have allowed : blocked.testBit v.val = false := by
            cases h : blocked.testBit v.val
            · rfl
            · exact (nocycle ((pruner.sound base h).mono (addEdge_le sub edge))).elim
          simp [offered, edge.ne, known', allowed]
        have nodup : (offered mask u blocked).Nodup := (List.nodup_finRange n).filter _
        obtain ⟨group, mem, edges⟩ := realized_group sub degrees endp _ nodup covers
        let guide : Guidance n := ⟨fun _ => none, pruner.pair⟩
        obtain ⟨before, after, checked⟩ := runGuidedChildren_success
          (childStep guide u mask) (visit) yes mem
          (fun _ _ _ ok => childStep_realizes guide u mask group nocycle sub edges ok)
        have base' := base.imp (fun _ _ h => addAll_contains u group mask h)
        exact nocycle (visit_sound checked base' (addAll_symmetric group u sym) (addAll_le group sub edges))
      next => cases yes

def runProgramStep (n : ℕ) (pruner : ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α)) (endpoint : ℕ → ℕ → Option (List (Fin n)))
    (visit : ℕ → ProgramTrace α → Option (ProgramTrace α))
    (mask : ℕ) (trace : ProgramTrace α) : Option (ProgramTrace α) :=
  runCertifiedProgramStep n pruner read (checkedEndpoint endpoint) visit mask trace

theorem runProgramStep_sound (pruner : ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α))
    (endpoint : ℕ → ℕ → Option (List (Fin n)))
    (visit : ℕ → ProgramTrace α → Option (ProgramTrace α))
    {mask : ℕ} {trace rest : ProgramTrace α}
    (yes : runProgramStep n pruner read endpoint visit mask trace = some rest)
    (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj]
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (sym : SymmetricMask n mask) (sub : graph n mask ≤ Q)
    (degrees : ∀ u, HasEndpoint Q u → target u ≤ Q.degree u)
    (visit_sound : ∀ {m : ℕ} {before after : ProgramTrace α}, visit m before = some after →
      (List.finRange n).IsChain (graph n m).Adj → SymmetricMask n m → graph n m ≤ Q →
      HasForbidden Q) : HasForbidden Q := by
  exact runCertifiedProgramStep_sound pruner read (checkedEndpoint endpoint) visit yes Q base sym sub degrees visit_sound

def refuteProgramWith (n : ℕ) (pruner : ProgramPruner n) (read : α → Option (ℕ × ℕ × α))
    (endpoint : ℕ → ℕ → Option (List (Fin n))) :
    ℕ → ℕ → ProgramTrace α → Option (ProgramTrace α)
  | 0, _, _ => none
  | fuel + 1, mask, trace =>
    runProgramStep n pruner read endpoint (refuteProgramWith n pruner read endpoint fuel) mask trace

theorem refuteProgramWith_sound (pruner : ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α)) (endpoint : ℕ → ℕ → Option (List (Fin n))) (fuel : ℕ)
    {mask : ℕ} {trace rest : ProgramTrace α}
    (yes : refuteProgramWith n pruner read endpoint fuel mask trace = some rest)
    (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj]
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (sym : SymmetricMask n mask) (sub : graph n mask ≤ Q)
    (degrees : ∀ u, HasEndpoint Q u → target u ≤ Q.degree u) : HasForbidden Q := by
  induction fuel generalizing mask trace rest with
  | zero => simp [refuteProgramWith] at yes
  | succ fuel ih =>
    exact runProgramStep_sound pruner read endpoint _ yes Q base sym sub degrees
      (fun ok b s sub => ih ok b s sub)

def refuteProgramTrace (n : ℕ) (pruner : ProgramPruner n) (read : α → Option (ℕ × ℕ × α)) :=
  refuteProgramWith n pruner read (defaultEndpoint n)

theorem refuteProgramTrace_sound (pruner : ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α)) (fuel : ℕ)
    {mask : ℕ} {trace rest : ProgramTrace α}
    (yes : refuteProgramTrace n pruner read fuel mask trace = some rest)
    (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj]
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (sym : SymmetricMask n mask) (sub : graph n mask ≤ Q)
    (degrees : ∀ u, HasEndpoint Q u → target u ≤ Q.degree u) : HasForbidden Q :=
  refuteProgramWith_sound pruner read (defaultEndpoint n) fuel yes Q base sym sub degrees

def checkProgramTrace (n : ℕ) (pruner : ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α)) (empty : α → Bool) (trace : ProgramTrace α) : Bool :=
  match refuteProgramTrace n pruner read (n*n+1) (initialMask n) trace with
  | some ⟨nodes, []⟩ => empty nodes
  | _ => false

theorem finiteClaim_of_programTraces (cap : ℕ) (pruner : (n : ℕ) → ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α)) (empty : α → Bool) (traces : ℕ → ProgramTrace α)
    (base : ∀ n, (List.finRange n).IsChain (graph n (initialMask n)).Adj)
    (checks : ∀ n, 0 < n → n ≤ cap → checkProgramTrace n (pruner n) read empty (traces n) = true) :
    FiniteClaim cap := by
  intro n pos bound Q _ chain degrees
  have checked := checks n pos bound
  unfold checkProgramTrace at checked
  split at checked
  next eq =>
    exact refuteProgramTrace_sound (pruner n) read (n*n+1) eq Q (base n)
      (initialMask_symmetric n) (initialMask_le chain) degrees
  next => cases checked

end Checker

end Erdos64SmallEnumeration
