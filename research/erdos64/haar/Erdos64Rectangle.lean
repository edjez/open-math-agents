import Erdos64Haar
import Erdos64Defects
import Mathlib.Data.Fin.VecNotation

/-! A four-cell L of locally commuting shifts forces a cycle of length 4, 8, or 16. -/

namespace Erdos64Rectangle

open SimpleGraph Erdos64Haar

/-- The ten corner labels in order `(0,0), …, (0,3), (1,0), …, (1,3), (2,0), (2,1)`.
The first coordinate is the exponent of `U` and the second that of `V`. -/
abbrev Cell := Fin 10

/-- Increasing the first or second coordinate, respectively. -/
inductive Shift where
  | east | north
  deriving DecidableEq

/-- Edges of the four squares based at `(0,0), (0,1), (0,2), (1,0)`. -/
def shiftEdges : Shift → List (Cell × Cell)
  | .east => [(0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 9)]
  | .north => [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (6, 7), (8, 9)]

variable {I W : Type*}

/-- Adjacency in a graph formed from the three matching maps `id`, `U`, and `V`. -/
def graph0 (U V : I → I) : SimpleGraph (Bool × I) where
  Adj := patchAdj (fun i j => j = i ∨ j = U i ∨ j = V i)
  symm := ⟨by rintro ⟨(_ | _), _⟩ ⟨(_ | _), _⟩ <;> exact id⟩
  loopless := ⟨by rintro ⟨(_ | _), _⟩ <;> exact id⟩

instance [DecidableEq I] (U V : I → I) : DecidableRel (graph0 U V).Adj := by
  unfold graph0
  infer_instance

/-- The lengths certified for this local patch. -/
def HasDyadicCycle (G : SimpleGraph W) : Prop :=
  ∃ (k : ℕ) (w : W) (c : G.Walk w w), 2 ≤ k ∧ k ≤ 4 ∧ c.IsCycle ∧ c.length = 2^k

/-- Data to interpret the labels of the patch in an arbitrary graph. -/
structure Patch (G : SimpleGraph W) (U V : I → I) (F : Cell → I) where
  injectiveU : Function.Injective U
  injectiveV : Function.Injective V
  idU : ∀ i, i ≠ U i
  idV : ∀ i, i ≠ V i
  distinct : ∀ i, U i ≠ V i
  east : ∀ i j, (i,j) ∈ shiftEdges .east → F j = U (F i)
  north : ∀ i j, (i,j) ∈ shiftEdges .north → F j = V (F i)
  left : I → W
  right : I → W
  left_injective : Function.Injective left
  right_injective : Function.Injective right
  disjoint : ∀ i j, left i ≠ right j
  edge : ∀ i j, j = i ∨ j = U i ∨ j = V i → G.Adj (left i) (right j)

private abbrev Pair := Cell × Cell

private def known (facts : List Pair) (i j : Cell) : Prop :=
  i = j ∨ (i,j) ∈ facts ∨ (j,i) ∈ facts

private instance (facts : List Pair) (i j : Cell) : Decidable (known facts i j) := by
  unfold known
  infer_instance

private def holds (F : Cell → I) (facts : List Pair) : Prop := ∀ p ∈ facts, F p.1 = F p.2

private theorem known_sound {F : Cell → I} {facts : List Pair} (h : holds F facts)
    {i j : Cell} (he : known facts i j) : F i = F j := by
  rcases he with rfl | hmem | hmem
  · rfl
  · exact h _ hmem
  · exact (h _ hmem).symm

private inductive Rule where
  | trans (i j k : Cell)
  | forward (d : Shift) (i j i' j' : Cell)
  | reverse (d : Shift) (i j i' j' : Cell)

private def Rule.output : Rule → Pair
  | .trans i _ k => (i,k)
  | .forward _ _ _ i' j' => (i',j')
  | .reverse _ i j _ _ => (i,j)

private def Rule.valid (facts : List Pair) : Rule → Prop
  | .trans i j k => known facts i j ∧ known facts j k
  | .forward d i j i' j' => (i,i') ∈ shiftEdges d ∧ (j,j') ∈ shiftEdges d ∧ known facts i j
  | .reverse d i j i' j' => (i,i') ∈ shiftEdges d ∧ (j,j') ∈ shiftEdges d ∧ known facts i' j'

private instance (facts : List Pair) (r : Rule) : Decidable (r.valid facts) := by
  cases r <;> unfold Rule.valid <;> infer_instance

private def rulesValid (facts : List Pair) : List Rule → Prop
  | [] => True
  | r :: rs => r.valid facts ∧ rulesValid (r.output :: facts) rs

private def rulesDecidable (facts : List Pair) (rules : List Rule) : Decidable (rulesValid facts rules) :=
  match rules with
  | [] => isTrue trivial
  | r :: rs => @instDecidableAnd _ _ (inferInstanceAs (Decidable (r.valid facts)))
      (rulesDecidable (r.output :: facts) rs)

private instance (facts : List Pair) (rules : List Rule) : Decidable (rulesValid facts rules) :=
  rulesDecidable facts rules

private def closeFacts (facts : List Pair) : List Rule → List Pair
  | [] => facts
  | r :: rs => closeFacts (r.output :: facts) rs

variable {G : SimpleGraph W} {U V : I → I} {F : Cell → I}

private theorem rule_sound (P : Patch G U V F) (facts : List Pair) (h : holds F facts)
    (rule : Rule) (hr : rule.valid facts) : F rule.output.1 = F rule.output.2 := by
  cases rule with
  | trans i j k => exact (known_sound h hr.1).trans (known_sound h hr.2)
  | forward d i j i' j' =>
    obtain ⟨hi, hj, he⟩ := hr
    have e := known_sound h he
    cases d
    · exact (P.east _ _ hi).trans ((congrArg U e).trans (P.east _ _ hj).symm)
    · exact (P.north _ _ hi).trans ((congrArg V e).trans (P.north _ _ hj).symm)
  | reverse d i j i' j' =>
    obtain ⟨hi, hj, he⟩ := hr
    have e := known_sound h he
    cases d
    · exact P.injectiveU ((P.east _ _ hi).symm.trans (e.trans (P.east _ _ hj)))
    · exact P.injectiveV ((P.north _ _ hi).symm.trans (e.trans (P.north _ _ hj)))

private theorem holds_cons {facts : List Pair} {p : Pair} (h : holds F facts) (hp : F p.1 = F p.2) :
    holds F (p :: facts) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hp
  · exact h _ hq

private theorem trace_sound (P : Patch G U V F) (rules : List Rule) (facts : List Pair)
    (h : holds F facts) (hr : rulesValid facts rules) : holds F (closeFacts facts rules) := by
  induction rules generalizing facts with
  | nil => exact h
  | cons r rs ih => exact ih _ (holds_cons h (rule_sound P facts h r hr.1)) hr.2

private theorem transition (P : Patch G U V F) (facts target : List Pair) (p : Pair) (rules : List Rule)
    (hr : rulesValid (p :: facts) rules)
    (ht : ∀ q ∈ target, known (closeFacts (p :: facts) rules) q.1 q.2)
    (h : holds F facts) (hp : F p.1 = F p.2) : holds F target :=
  fun q hq => known_sound (trace_sound P rules _ (holds_cons h hp) hr) (ht q hq)

private def forbidden (i j : Cell) : Prop :=
  (i,j) ∈ shiftEdges .east ∨ (i,j) ∈ shiftEdges .north ∨
    ∃ p ∈ (shiftEdges .east).product (shiftEdges .north), p.1.1 = p.2.1 ∧ p.1.2 = i ∧ p.2.2 = j

private instance (i j : Cell) : Decidable (forbidden i j) := by
  unfold forbidden
  infer_instance

private theorem forbidden_sound (P : Patch G U V F) (i j : Cell) (h : forbidden i j) : F i ≠ F j := by
  rcases h with he | hn | ⟨⟨⟨a,b⟩,⟨c,d⟩⟩, hp, hac, hbi, hdj⟩
  · rw [P.east _ _ he]; exact P.idU _
  · rw [P.north _ _ hn]; exact P.idV _
  · simp only at hac hbi hdj
    subst c i j
    obtain ⟨he, hn⟩ := List.mem_product.mp hp
    rw [P.east _ _ he, P.north _ _ hn]
    exact P.distinct _

private theorem contradiction (P : Patch G U V F) (facts : List Pair) {i j : Cell}
    (hb : forbidden i j) (hk : known facts i j) (h : holds F facts) : HasDyadicCycle G :=
  (forbidden_sound P i j hb (known_sound h hk)).elim

private def edges : List Pair := (List.finRange 10).map (fun i => (i,i)) ++
  shiftEdges .east ++ shiftEdges .north

private def patchIncidence (facts : List Pair) (i j : Cell) : Prop :=
  ∃ q ∈ edges, known facts i q.1 ∧ known facts j q.2

private instance (facts : List Pair) : DecidableRel (patchIncidence facts) := by
  intro i j
  unfold patchIncidence
  infer_instance

private theorem patchIncidence_sound (P : Patch G U V F) (facts : List Pair) (h : holds F facts)
    (i j : Cell) (he : patchIncidence facts i j) : G.Adj (P.left (F i)) (P.right (F j)) := by
  obtain ⟨⟨a,b⟩, hmem, ha, hb⟩ := he
  rw [known_sound h ha, known_sound h hb]
  apply P.edge
  simp only [edges, List.mem_append, List.mem_map] at hmem
  rcases hmem with (⟨k, _, hk⟩ | hE) | hN
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk; exact Or.inl rfl
  · exact Or.inr (Or.inl (P.east _ _ hE))
  · exact Or.inr (Or.inr (P.north _ _ hN))

private theorem tryCycle (P : Patch G U V F) (facts : List Pair) (x : Bool × Cell)
    (xs : List (Bool × Cell)) (k : ℕ) (h : holds F facts)
    (he : List.IsChain (patchAdj (patchIncidence facts)) (x :: (xs ++ [x])))
    (hk : 2 ≤ k ∧ k ≤ 4) (hlen : (x :: xs).length = 2^k)
    (next : ∀ p ∈ sameSidePairs (x :: xs), F p.1 = F p.2 → HasDyadicCycle G) : HasDyadicCycle G := by
  classical
  by_cases hn : ∀ p ∈ sameSidePairs (x :: xs), F p.1 ≠ F p.2
  · have h3 : 3 ≤ (x :: xs).length := by
      rw [hlen]
      exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hk.1)
    obtain ⟨c, hc, hcLen⟩ := patchCycleOfPairs F P.left P.right P.left_injective P.right_injective
      P.disjoint (patchIncidence facts) (patchIncidence_sound P facts h) x xs he h3 hn
    exact ⟨k, _, c, hk.1, hk.2, hc, hcLen.trans hlen⟩
  · push Not at hn
    obtain ⟨p, hp, heq⟩ := hn
    exact next p hp heq

/- Each node tests a listed cycle using the current label equalities. Every possible collision
between two same-side labels leads to a stronger equality list. A leaf rejects an equality
between positions forced to have distinct labels by the matching hypotheses. -/

-- BEGIN GENERATED CERTIFICATE
-- Search data from `rect_lean.py`.
private def node0Facts : List Pair := []
private def node1Facts : List Pair := [(4, 0), (5, 1), (6, 2), (7, 3), (8, 0), (9, 1)]
private def node2Facts : List Pair := [(8, 0), (9, 1)]
private def node3Facts : List Pair := [(5, 0), (6, 1), (7, 2), (9, 4)]
private def node4Facts : List Pair := [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0)]
private def node5Facts : List Pair := [(6, 0), (7, 1)]
private def node6Facts : List Pair := [(2, 0), (3, 1), (4, 0), (5, 1), (6, 0), (7, 1), (8, 0), (9, 1)]
private def node7Facts : List Pair := [(4, 2), (5, 3), (6, 0), (7, 1), (8, 0), (9, 1)]
private def node8Facts : List Pair := [(3, 0), (4, 1), (5, 2), (6, 0), (7, 1), (8, 2), (9, 0)]
private def node9Facts : List Pair := [(3, 0), (7, 4)]
private def node10Facts : List Pair := [(1, 0), (2, 0), (3, 0), (5, 4), (6, 4), (7, 4), (9, 8)]
private def node11Facts : List Pair := [(3, 0), (4, 0), (5, 1), (6, 2), (7, 0), (8, 0), (9, 1)]
private def node12Facts : List Pair := [(3, 0), (4, 2), (5, 0), (6, 1), (7, 2), (8, 1), (9, 2)]
private def node13Facts : List Pair := [(2, 0), (3, 1), (6, 4), (7, 5)]
private def node14Facts : List Pair := [(4, 3), (8, 7)]
private def node15Facts : List Pair := [(2, 0), (3, 1), (4, 1), (5, 0), (6, 1), (7, 0), (8, 0), (9, 1)]
private def node16Facts : List Pair := [(4, 3), (5, 0), (6, 1), (7, 2), (8, 2), (9, 3)]
private def node17Facts : List Pair := [(4, 2), (5, 3), (8, 6), (9, 7)]
private def node18Facts : List Pair := [(4, 1), (5, 2), (6, 3), (8, 2), (9, 3)]
private def node19Facts : List Pair := [(8, 3)]
private def node20Facts : List Pair := [(2, 0), (3, 1), (6, 4), (7, 5), (8, 1), (9, 0)]
private def node21Facts : List Pair := [(1, 0), (2, 0), (3, 0), (5, 4), (6, 4), (7, 4), (8, 0), (9, 0)]
private def node22Facts : List Pair := [(8, 2), (9, 3)]
private def node23Facts : List Pair := [(8, 1), (9, 2)]

private theorem node4 (P : Patch G U V F) (h : holds F node4Facts) : HasDyadicCycle G := by
  exact contradiction P node4Facts (i := 0) (j := 4) (by decide) (by decide) h

private theorem node6 (P : Patch G U V F) (h : holds F node6Facts) : HasDyadicCycle G := by
  exact contradiction P node6Facts (i := 0) (j := 4) (by decide) (by decide) h

private theorem node15 (P : Patch G U V F) (h : holds F node15Facts) : HasDyadicCycle G := by
  exact contradiction P node15Facts (i := 4) (j := 1) (by decide) (by decide) h

private theorem node21 (P : Patch G U V F) (h : holds F node21Facts) : HasDyadicCycle G := by
  exact contradiction P node21Facts (i := 0) (j := 1) (by decide) (by decide) h

private theorem node8 (P : Patch G U V F) (h : holds F node8Facts) : HasDyadicCycle G := by
  exact contradiction P node8Facts (i := 4) (j := 1) (by decide) (by decide) h

private theorem node10 (P : Patch G U V F) (h : holds F node10Facts) : HasDyadicCycle G := by
  exact contradiction P node10Facts (i := 0) (j := 1) (by decide) (by decide) h

private theorem node11 (P : Patch G U V F) (h : holds F node11Facts) : HasDyadicCycle G := by
  exact contradiction P node11Facts (i := 0) (j := 4) (by decide) (by decide) h

private theorem node12 (P : Patch G U V F) (h : holds F node12Facts) : HasDyadicCycle G := by
  refine tryCycle P node12Facts (false, 0)
    [(true, 0), (false, 1), (true, 1)]
    2 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(0, 1)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact node4 P (transition P node12Facts node4Facts (0, 1)
      [.trans 0 1 6, .trans 0 1 8, .trans 1 0 3, .trans 1 0 5, .reverse .north 0 2 1 3,
       .reverse .north 0 4 1 5, .forward .north 0 6 1 7, .forward .north 0 8 1 9, .trans 0 1 7,
       .trans 0 1 9]
      (by decide) (by decide) h he)

private theorem node1 (P : Patch G U V F) (h : holds F node1Facts) : HasDyadicCycle G := by
  exact contradiction P node1Facts (i := 0) (j := 4) (by decide) (by decide) h

private theorem node7 (P : Patch G U V F) (h : holds F node7Facts) : HasDyadicCycle G := by
  refine tryCycle P node7Facts (false, 0)
    [(true, 0), (false, 2), (true, 2)]
    2 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(0, 2)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact node6 P (transition P node7Facts node6Facts (0, 2)
      [.trans 0 2 4, .forward .north 0 2 1 3, .forward .north 0 4 1 5]
      (by decide) (by decide) h he)

private theorem node16 (P : Patch G U V F) (h : holds F node16Facts) : HasDyadicCycle G := by
  refine tryCycle P node16Facts (false, 0)
    [(true, 0), (false, 1), (true, 1)]
    2 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(0, 1)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact node4 P (transition P node16Facts node4Facts (0, 1)
      [.trans 0 1 6, .trans 1 0 5, .trans 5 0 6, .reverse .east 1 2 5 6,
       .reverse .north 0 4 1 5, .forward .north 0 6 1 7, .forward .north 1 2 2 3, .trans 0 1 2,
       .trans 0 1 7, .trans 0 2 3, .trans 0 2 8, .trans 0 3 9]
      (by decide) (by decide) h he)

private theorem node20 (P : Patch G U V F) (h : holds F node20Facts) : HasDyadicCycle G := by
  refine tryCycle P node20Facts (false, 0)
    [(true, 0), (false, 5), (true, 4)]
    2 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(0, 5), (0, 4)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact node4 P (transition P node20Facts node4Facts (0, 5)
      [.trans 0 5 7, .trans 2 0 5, .trans 5 0 9, .trans 7 0 9, .reverse .east 1 5 5 9,
       .reverse .east 3 5 7 9, .reverse .north 0 4 1 5, .reverse .north 1 4 2 5,
       .forward .north 1 5 2 6, .reverse .north 4 8 5 9, .trans 0 2 6, .trans 0 4 1,
       .trans 0 4 8, .trans 0 5 3]
      (by decide) (by decide) h he)
  · exact node4 P (transition P node20Facts node4Facts (0, 4)
      [.trans 0 4 6, .trans 2 0 4, .trans 4 0 9, .trans 6 0 9, .forward .east 0 4 4 8,
       .reverse .east 0 5 4 9, .reverse .east 2 5 6 9, .forward .north 0 5 1 6,
       .reverse .north 1 4 2 5, .forward .north 1 6 2 7, .forward .north 2 4 3 5, .trans 0 2 7,
       .trans 0 4 1, .trans 0 4 8, .trans 0 5 3]
      (by decide) (by decide) h he)

private theorem node18 (P : Patch G U V F) (h : holds F node18Facts) : HasDyadicCycle G := by
  exact contradiction P node18Facts (i := 4) (j := 1) (by decide) (by decide) h

private theorem node3 (P : Patch G U V F) (h : holds F node3Facts) : HasDyadicCycle G := by
  refine tryCycle P node3Facts (false, 0)
    [(true, 0), (false, 1), (true, 1)]
    2 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(0, 1)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact node4 P (transition P node3Facts node4Facts (0, 1)
      [.trans 0 1 6, .trans 1 0 5, .trans 5 0 6, .reverse .east 1 2 5 6, .forward .east 1 5 5 9,
       .reverse .north 0 4 1 5, .forward .north 0 6 1 7, .forward .north 1 2 2 3,
       .reverse .north 4 8 5 9, .trans 0 1 2, .trans 0 1 7, .trans 0 2 3, .trans 0 4 8,
       .trans 0 4 9]
      (by decide) (by decide) h he)

private theorem node13 (P : Patch G U V F) (h : holds F node13Facts) : HasDyadicCycle G := by
  refine tryCycle P node13Facts (false, 0)
    [(true, 0), (false, 1), (true, 1)]
    2 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(0, 1)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact node10 P (transition P node13Facts node10Facts (0, 1)
      [.trans 0 1 3, .forward .east 0 1 4 5, .forward .east 0 3 4 7, .forward .east 4 5 8 9]
      (by decide) (by decide) h he)

private theorem node17 (P : Patch G U V F) (h : holds F node17Facts) : HasDyadicCycle G := by
  refine tryCycle P node17Facts (false, 0)
    [(true, 2), (false, 1), (true, 1)]
    2 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(0, 1), (2, 1)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact node4 P (transition P node17Facts node4Facts (0, 1)
      [.forward .east 0 1 4 5, .forward .north 0 1 1 2, .forward .north 1 2 2 3,
       .forward .north 4 5 5 6, .forward .north 5 6 6 7, .trans 0 1 2, .trans 0 2 3,
       .trans 0 2 4, .trans 0 3 5, .trans 0 5 6, .trans 0 6 7, .trans 0 6 8, .trans 0 7 9]
      (by decide) (by decide) h he)
  · exact node4 P (transition P node17Facts node4Facts (2, 1)
      [.trans 1 2 4, .forward .east 1 2 5 6, .forward .east 1 4 5 8, .reverse .north 0 1 1 2,
       .forward .north 1 2 2 3, .forward .north 1 4 2 5, .forward .north 2 5 3 6,
       .forward .north 5 6 6 7, .forward .north 5 8 6 9, .trans 0 1 2, .trans 0 1 4,
       .trans 0 2 3, .trans 0 2 5, .trans 0 3 6, .trans 0 5 8, .trans 0 6 7, .trans 0 6 9]
      (by decide) (by decide) h he)

private theorem node2 (P : Patch G U V F) (h : holds F node2Facts) : HasDyadicCycle G := by
  refine tryCycle P node2Facts (false, 0)
    [(true, 0), (false, 4), (true, 4)]
    2 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(0, 4)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact node1 P (transition P node2Facts node1Facts (0, 4)
      [.forward .north 0 4 1 5, .forward .north 1 5 2 6, .forward .north 2 6 3 7]
      (by decide) (by decide) h he)

private theorem node5 (P : Patch G U V F) (h : holds F node5Facts) : HasDyadicCycle G := by
  refine tryCycle P node5Facts (false, 0)
    [(true, 0), (false, 2), (true, 2), (false, 1), (true, 5), (false, 4), (true, 4)]
    3 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(0, 2), (0, 1), (0, 4), (0, 5), (2, 1), (2, 4), (2, 5), (1, 4), (5, 4)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node6 P (transition P node5Facts node6Facts (0, 2)
      [.trans 2 0 6, .forward .east 0 2 4 6, .forward .north 0 2 1 3, .reverse .north 1 5 2 6,
       .trans 0 6 4, .forward .east 0 4 4 8, .forward .east 1 5 5 9, .trans 0 4 8, .trans 1 5 9]
      (by decide) (by decide) h he)
  · exact node4 P (transition P node5Facts node4Facts (0, 1)
      [.trans 0 1 7, .trans 1 0 6, .trans 6 0 7, .forward .east 0 1 4 5, .reverse .east 2 3 6 7,
       .forward .north 0 1 1 2, .reverse .north 0 5 1 6, .trans 0 1 2, .trans 0 2 3,
       .trans 0 5 4, .forward .east 0 4 4 8, .forward .east 0 5 4 9, .trans 0 4 8, .trans 0 4 9]
      (by decide) (by decide) h he)
  · exact node6 P (transition P node5Facts node6Facts (0, 4)
      [.trans 4 0 6, .reverse .east 0 2 4 6, .forward .east 0 4 4 8, .forward .north 0 2 1 3,
       .forward .north 0 4 1 5, .forward .north 4 8 5 9, .trans 0 4 8, .trans 1 5 9]
      (by decide) (by decide) h he)
  · exact node4 P (transition P node5Facts node4Facts (0, 5)
      [.trans 5 0 6, .forward .east 0 5 4 9, .reverse .east 1 2 5 6, .reverse .north 0 1 1 2,
       .forward .north 1 2 2 3, .reverse .north 4 5 5 6, .trans 0 1 2, .trans 0 1 7,
       .trans 0 2 3, .trans 0 5 4, .trans 1 0 4, .trans 1 4 9, .reverse .north 0 8 1 9,
       .trans 0 1 9]
      (by decide) (by decide) h he)
  · exact node4 P (transition P node5Facts node4Facts (2, 1)
      [.forward .east 1 2 5 6, .reverse .north 0 1 1 2, .forward .north 1 2 2 3, .trans 0 1 2,
       .trans 0 1 7, .trans 0 2 3, .trans 0 6 5, .trans 1 0 5, .forward .east 0 5 4 9,
       .forward .east 1 5 5 9, .reverse .north 0 4 1 5, .reverse .north 4 8 5 9, .trans 0 4 8,
       .trans 0 4 9]
      (by decide) (by decide) h he)
  · exact node7 P (transition P node5Facts node7Facts (2, 4)
      [.forward .east 2 4 6 8, .forward .north 2 4 3 5, .forward .north 6 8 7 9, .trans 0 6 8,
       .trans 1 7 9]
      (by decide) (by decide) h he)
  · exact node8 P (transition P node5Facts node8Facts (2, 5)
      [.forward .east 2 5 6 9, .reverse .north 1 4 2 5, .forward .north 2 5 3 6,
       .reverse .north 5 8 6 9, .trans 0 6 3, .trans 0 6 9, .trans 2 5 8]
      (by decide) (by decide) h he)
  · exact node8 P (transition P node5Facts node8Facts (1, 4)
      [.trans 4 1 7, .reverse .east 0 3 4 7, .forward .east 1 4 5 8, .forward .north 1 4 2 5,
       .forward .north 5 8 6 9, .trans 0 6 9, .trans 2 5 8]
      (by decide) (by decide) h he)
  · exact node4 P (transition P node5Facts node4Facts (5, 4)
      [.reverse .east 0 1 4 5, .forward .north 0 1 1 2, .forward .north 1 2 2 3,
       .forward .north 4 5 5 6, .trans 0 1 2, .trans 0 1 7, .trans 0 2 3, .trans 0 6 5,
       .trans 1 0 5, .forward .east 0 5 4 9, .forward .east 1 5 5 9, .reverse .north 0 4 1 5,
       .reverse .north 4 8 5 9, .trans 0 4 8, .trans 0 4 9]
      (by decide) (by decide) h he)

private theorem node9 (P : Patch G U V F) (h : holds F node9Facts) : HasDyadicCycle G := by
  refine tryCycle P node9Facts (false, 0)
    [(true, 0), (false, 2), (true, 2), (false, 1), (true, 5), (false, 4), (true, 4)]
    3 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(0, 2), (0, 1), (0, 4), (0, 5), (2, 1), (2, 4), (2, 5), (1, 4), (5, 4)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node10 P (transition P node9Facts node10Facts (0, 2)
      [.trans 2 0 3, .forward .east 0 2 4 6, .forward .east 2 3 6 7, .reverse .north 1 2 2 3,
       .reverse .north 5 6 6 7, .trans 0 2 1, .trans 4 6 5, .forward .east 4 5 8 9]
      (by decide) (by decide) h he)
  · exact node10 P (transition P node9Facts node10Facts (0, 1)
      [.trans 1 0 3, .forward .east 0 1 4 5, .forward .east 1 3 5 7, .forward .east 4 5 8 9,
       .reverse .north 0 2 1 3, .reverse .north 4 6 5 7]
      (by decide) (by decide) h he)
  · exact node11 P (transition P node9Facts node11Facts (0, 4)
      [.trans 0 4 7, .forward .east 0 4 4 8, .forward .north 0 4 1 5, .forward .north 1 5 2 6,
       .forward .north 4 8 5 9, .trans 0 4 8, .trans 1 5 9]
      (by decide) (by decide) h he)
  · exact node12 P (transition P node9Facts node12Facts (0, 5)
      [.trans 3 0 5, .forward .east 0 5 4 9, .forward .east 3 5 7 9, .forward .north 0 5 1 6,
       .forward .north 1 6 2 7, .reverse .north 2 4 3 5, .reverse .north 6 8 7 9, .trans 1 6 8,
       .trans 2 4 9]
      (by decide) (by decide) h he)
  · exact node10 P (transition P node9Facts node10Facts (2, 1)
      [.forward .east 1 2 5 6, .reverse .north 0 1 1 2, .reverse .north 4 5 5 6, .trans 0 1 2,
       .trans 4 5 6, .forward .east 4 5 8 9]
      (by decide) (by decide) h he)
  · exact node12 P (transition P node9Facts node12Facts (2, 4)
      [.trans 2 4 7, .forward .east 2 4 6 8, .reverse .north 1 6 2 7, .forward .north 2 4 3 5,
       .forward .north 6 8 7 9, .trans 0 3 5, .trans 1 6 8, .trans 2 7 9]
      (by decide) (by decide) h he)
  · exact node8 P (transition P node9Facts node8Facts (2, 5)
      [.forward .east 2 5 6 9, .reverse .north 1 4 2 5, .forward .north 2 5 3 6,
       .reverse .north 5 8 6 9, .trans 0 3 6, .trans 0 6 9, .trans 1 4 7, .trans 2 5 8]
      (by decide) (by decide) h he)
  · exact node8 P (transition P node9Facts node8Facts (1, 4)
      [.trans 1 4 7, .forward .east 1 4 5 8, .reverse .north 0 6 1 7, .forward .north 1 4 2 5,
       .forward .north 5 8 6 9, .trans 0 6 9, .trans 2 5 8]
      (by decide) (by decide) h he)
  · exact node10 P (transition P node9Facts node10Facts (5, 4)
      [.trans 5 4 7, .reverse .east 0 1 4 5, .reverse .east 1 3 5 7, .forward .east 4 5 8 9,
       .reverse .north 0 2 1 3, .reverse .north 4 6 5 7]
      (by decide) (by decide) h he)

private theorem node14 (P : Patch G U V F) (h : holds F node14Facts) : HasDyadicCycle G := by
  refine tryCycle P node14Facts (false, 0)
    [(true, 3), (false, 2), (true, 6), (false, 5), (true, 5), (false, 1), (true, 1)]
    3 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(0, 2), (0, 5), (0, 1), (3, 6), (3, 5), (3, 1), (2, 5), (2, 1), (6, 5), (6, 1), (5, 1)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node15 P (transition P node14Facts node15Facts (0, 2)
      [.forward .east 0 2 4 6, .forward .north 0 2 1 3, .forward .north 4 6 5 7, .trans 1 3 4,
       .trans 1 4 6, .trans 5 7 8, .reverse .north 0 5 1 6, .forward .north 1 6 2 7,
       .forward .north 5 8 6 9, .trans 0 2 7, .trans 0 5 8, .trans 1 6 9]
      (by decide) (by decide) h he)
  · exact node16 P (transition P node14Facts node16Facts (0, 5)
      [.forward .east 0 5 4 9, .forward .north 0 5 1 6, .forward .north 1 6 2 7, .trans 2 7 8,
       .trans 3 4 9]
      (by decide) (by decide) h he)
  · exact node4 P (transition P node14Facts node4Facts (0, 1)
      [.forward .east 0 1 4 5, .forward .east 4 5 8 9, .forward .north 0 1 1 2,
       .forward .north 1 2 2 3, .forward .north 4 5 5 6, .forward .north 5 6 6 7, .trans 0 1 2,
       .trans 0 2 3, .trans 0 3 4, .trans 0 4 5, .trans 0 5 6, .trans 0 6 7, .trans 0 7 8,
       .trans 0 8 9]
      (by decide) (by decide) h he)
  · exact node15 P (transition P node14Facts node15Facts (3, 6)
      [.trans 4 3 6, .reverse .east 0 2 4 6, .forward .north 0 2 1 3, .reverse .north 2 5 3 6,
       .forward .north 4 6 5 7, .trans 0 2 5, .trans 0 5 7, .trans 0 7 8, .trans 1 3 4,
       .trans 1 3 6, .forward .north 0 8 1 9]
      (by decide) (by decide) h he)
  · exact node4 P (transition P node14Facts node4Facts (3, 5)
      [.trans 4 3 5, .reverse .east 0 1 4 5, .forward .east 3 5 7 9, .forward .north 0 1 1 2,
       .forward .north 1 2 2 3, .reverse .north 2 4 3 5, .forward .north 4 5 5 6,
       .forward .north 5 6 6 7, .reverse .north 6 8 7 9, .trans 0 1 2, .trans 0 2 3,
       .trans 0 2 4, .trans 0 3 5, .trans 0 5 6, .trans 0 6 7, .trans 0 6 8, .trans 0 7 9]
      (by decide) (by decide) h he)
  · exact node15 P (transition P node14Facts node15Facts (3, 1)
      [.trans 1 3 4, .forward .east 1 3 5 7, .forward .east 1 4 5 8, .reverse .north 0 2 1 3,
       .forward .north 1 4 2 5, .forward .north 2 5 3 6, .forward .north 5 8 6 9, .trans 0 2 5,
       .trans 0 5 7, .trans 0 5 8, .trans 1 3 6, .trans 1 6 9]
      (by decide) (by decide) h he)
  · exact node15 P (transition P node14Facts node15Facts (2, 5)
      [.forward .east 2 5 6 9, .reverse .north 1 4 2 5, .forward .north 2 5 3 6,
       .reverse .north 5 8 6 9, .trans 1 4 3, .trans 2 5 8, .trans 2 8 7, .trans 3 6 9,
       .trans 4 3 6, .trans 4 3 9, .reverse .east 0 2 4 6, .reverse .east 0 5 4 9,
       .forward .north 0 5 1 6, .trans 0 2 7, .trans 0 2 8, .trans 1 3 9]
      (by decide) (by decide) h he)
  · exact node4 P (transition P node14Facts node4Facts (2, 1)
      [.forward .east 1 2 5 6, .reverse .north 0 1 1 2, .forward .north 1 2 2 3,
       .reverse .north 4 5 5 6, .forward .north 5 6 6 7, .trans 0 1 2, .trans 0 2 3,
       .trans 0 3 4, .trans 0 4 5, .trans 0 5 6, .trans 0 6 7, .trans 0 7 8,
       .forward .north 0 8 1 9, .trans 0 1 9]
      (by decide) (by decide) h he)
  · exact node4 P (transition P node14Facts node4Facts (6, 5)
      [.reverse .east 1 2 5 6, .reverse .north 0 1 1 2, .forward .north 1 2 2 3,
       .reverse .north 4 5 5 6, .forward .north 5 6 6 7, .trans 0 1 2, .trans 0 2 3,
       .trans 0 3 4, .trans 0 4 5, .trans 0 5 6, .trans 0 6 7, .trans 0 7 8,
       .forward .north 0 8 1 9, .trans 0 1 9]
      (by decide) (by decide) h he)
  · exact node16 P (transition P node14Facts node16Facts (6, 1)
      [.reverse .north 0 5 1 6, .forward .north 1 6 2 7, .trans 2 7 8, .forward .north 2 8 3 9]
      (by decide) (by decide) h he)
  · exact node11 P (transition P node14Facts node11Facts (5, 1)
      [.forward .east 1 5 5 9, .reverse .north 0 4 1 5, .forward .north 1 5 2 6,
       .reverse .north 4 8 5 9, .trans 0 4 3, .trans 0 4 8, .trans 0 8 7, .trans 1 5 9]
      (by decide) (by decide) h he)

private theorem node22 (P : Patch G U V F) (h : holds F node22Facts) : HasDyadicCycle G := by
  refine tryCycle P node22Facts (false, 1)
    [(true, 5), (false, 4), (true, 2)]
    2 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(1, 4), (5, 2)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact node18 P (transition P node22Facts node18Facts (1, 4)
      [.forward .north 1 4 2 5, .forward .north 2 5 3 6]
      (by decide) (by decide) h he)
  · exact node18 P (transition P node22Facts node18Facts (5, 2)
      [.trans 5 2 8, .reverse .east 1 4 5 8, .forward .north 2 5 3 6]
      (by decide) (by decide) h he)

private theorem node23 (P : Patch G U V F) (h : holds F node23Facts) : HasDyadicCycle G := by
  refine tryCycle P node23Facts (false, 0)
    [(true, 4), (false, 4), (true, 1)]
    2 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(0, 4), (4, 1)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact node4 P (transition P node23Facts node4Facts (0, 4)
      [.forward .east 0 4 4 8, .forward .north 0 4 1 5, .forward .north 1 5 2 6,
       .forward .north 4 8 5 9, .trans 0 4 8, .trans 0 8 1, .trans 1 0 4, .trans 1 5 9,
       .trans 1 9 2, .trans 2 1 4, .trans 4 1 9, .trans 4 2 6, .reverse .east 0 2 4 6,
       .reverse .east 0 5 4 9, .forward .north 0 2 1 3, .forward .north 0 5 1 6,
       .forward .north 1 6 2 7, .trans 0 1 3, .trans 0 1 6, .trans 0 1 9, .trans 0 2 7]
      (by decide) (by decide) h he)
  · exact node4 P (transition P node23Facts node4Facts (4, 1)
      [.trans 4 1 8, .reverse .east 0 4 4 8, .forward .east 1 4 5 8, .forward .north 0 4 1 5,
       .forward .north 1 4 2 5, .forward .north 1 5 2 6, .forward .north 2 5 3 6,
       .forward .north 2 6 3 7, .forward .north 4 8 5 9, .forward .north 5 8 6 9, .trans 0 4 1,
       .trans 0 4 8, .trans 0 8 5, .trans 1 5 2, .trans 1 5 9, .trans 1 9 6, .trans 2 1 4,
       .trans 2 6 3, .trans 3 2 4, .trans 4 1 6, .trans 4 3 7, .reverse .east 0 2 4 6,
       .reverse .east 0 3 4 7, .forward .north 1 6 2 7, .trans 0 1 6, .trans 0 1 9,
       .trans 0 2 7]
      (by decide) (by decide) h he)

private theorem node19 (P : Patch G U V F) (h : holds F node19Facts) : HasDyadicCycle G := by
  refine tryCycle P node19Facts (false, 0)
    [(true, 4), (false, 4), (true, 3), (false, 2), (true, 2), (false, 1), (true, 1)]
    3 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(0, 4), (0, 2), (0, 1), (4, 3), (4, 2), (4, 1), (3, 2), (3, 1), (2, 1)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node11 P (transition P node19Facts node11Facts (0, 4)
      [.forward .east 0 4 4 8, .forward .north 0 4 1 5, .forward .north 1 5 2 6,
       .forward .north 2 6 3 7, .forward .north 4 8 5 9, .trans 0 4 8, .trans 0 8 3,
       .trans 1 5 9, .trans 0 3 7]
      (by decide) (by decide) h he)
  · exact node20 P (transition P node19Facts node20Facts (0, 2)
      [.forward .east 0 2 4 6, .forward .north 0 2 1 3, .forward .north 4 6 5 7, .trans 1 3 8,
       .forward .north 1 8 2 9, .trans 0 2 9]
      (by decide) (by decide) h he)
  · exact node21 P (transition P node19Facts node21Facts (0, 1)
      [.forward .east 0 1 4 5, .forward .east 4 5 8 9, .forward .north 0 1 1 2,
       .forward .north 1 2 2 3, .forward .north 4 5 5 6, .forward .north 5 6 6 7, .trans 0 1 2,
       .trans 0 2 3, .trans 0 3 8, .trans 0 8 9, .trans 4 5 6, .trans 4 6 7]
      (by decide) (by decide) h he)
  · exact node11 P (transition P node19Facts node11Facts (4, 3)
      [.trans 4 3 8, .reverse .east 0 4 4 8, .forward .east 3 4 7 8, .forward .north 0 4 1 5,
       .forward .north 1 5 2 6, .forward .north 4 8 5 9, .trans 0 4 3, .trans 0 4 8,
       .trans 0 8 7, .trans 1 5 9]
      (by decide) (by decide) h he)
  · exact node4 P (transition P node19Facts node4Facts (4, 2)
      [.forward .east 2 4 6 8, .forward .north 2 4 3 5, .trans 3 8 6, .trans 5 3 6,
       .trans 5 3 8, .reverse .east 1 2 5 6, .reverse .east 1 4 5 8, .reverse .north 0 1 1 2,
       .forward .north 1 2 2 3, .forward .north 1 4 2 5, .forward .north 5 6 6 7,
       .forward .north 5 8 6 9, .trans 0 1 2, .trans 0 1 4, .trans 0 2 3, .trans 0 2 5,
       .trans 0 3 6, .trans 0 3 8, .trans 0 6 7, .trans 0 6 9]
      (by decide) (by decide) h he)
  · exact node4 P (transition P node19Facts node4Facts (4, 1)
      [.forward .east 1 4 5 8, .forward .north 1 4 2 5, .forward .north 2 5 3 6,
       .forward .north 5 8 6 9, .trans 2 5 8, .trans 2 8 3, .trans 3 2 5, .trans 3 6 9,
       .trans 5 3 6, .trans 5 3 9, .reverse .east 1 2 5 6, .reverse .east 1 5 5 9,
       .reverse .north 0 1 1 2, .reverse .north 0 4 1 5, .forward .north 1 5 2 6,
       .forward .north 2 6 3 7, .trans 0 1 2, .trans 0 1 5, .trans 0 2 3, .trans 0 2 6,
       .trans 0 2 8, .trans 0 3 7, .trans 0 3 9]
      (by decide) (by decide) h he)
  · exact node21 P (transition P node19Facts node21Facts (3, 2)
      [.trans 2 3 8, .forward .east 2 3 6 7, .reverse .north 1 2 2 3, .forward .north 2 8 3 9,
       .reverse .north 5 6 6 7, .trans 1 2 3, .trans 1 2 8, .trans 1 3 9, .trans 5 6 7,
       .trans 8 1 9, .reverse .east 4 5 8 9, .reverse .north 0 1 1 2, .reverse .north 0 2 1 3,
       .reverse .north 0 8 1 9, .reverse .north 4 6 5 7, .trans 0 1 3, .trans 0 1 9,
       .trans 4 5 7]
      (by decide) (by decide) h he)
  · exact node20 P (transition P node19Facts node20Facts (3, 1)
      [.trans 1 3 8, .forward .east 1 3 5 7, .reverse .north 0 2 1 3, .forward .north 1 8 2 9,
       .reverse .north 4 6 5 7, .trans 0 2 9]
      (by decide) (by decide) h he)
  · exact node21 P (transition P node19Facts node21Facts (2, 1)
      [.forward .east 1 2 5 6, .reverse .north 0 1 1 2, .forward .north 1 2 2 3,
       .reverse .north 4 5 5 6, .forward .north 5 6 6 7, .trans 0 1 2, .trans 0 2 3,
       .trans 0 3 8, .trans 4 5 6, .trans 4 6 7, .forward .north 0 8 1 9, .trans 0 1 9]
      (by decide) (by decide) h he)

private theorem node0 (P : Patch G U V F) (h : holds F node0Facts) : HasDyadicCycle G := by
  refine tryCycle P node0Facts (false, 0)
    [(true, 4), (false, 4), (true, 8), (false, 8), (true, 9), (false, 5), (true, 6), (false, 6),
     (true, 7), (false, 3), (true, 3), (false, 2), (true, 2), (false, 1), (true, 1)]
    4 h
    (by decide) (by decide) (by decide) ?_
  intro p hm he
  have hp := List.mem_eraseDups.mpr hm
  change p ∈
    [(0, 4), (0, 8), (0, 5), (0, 6), (0, 3), (0, 2), (0, 1), (4, 8), (4, 9), (4, 6), (4, 7),
     (4, 3), (4, 2), (4, 1), (4, 5), (8, 9), (8, 6), (8, 7), (8, 3), (8, 2), (8, 1), (8, 5),
     (9, 6), (9, 7), (9, 3), (9, 2), (9, 1), (5, 6), (5, 3), (5, 2), (5, 1), (6, 7), (6, 3),
     (6, 2), (6, 1), (7, 3), (7, 2), (7, 1), (3, 2), (3, 1), (2, 1)]
    at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl
  · exact node1 P (transition P node0Facts node1Facts (0, 4)
      [.forward .east 0 4 4 8, .forward .north 0 4 1 5, .forward .north 1 5 2 6,
       .forward .north 2 6 3 7, .forward .north 4 8 5 9, .trans 0 4 8, .trans 1 5 9]
      (by decide) (by decide) h he)
  · exact node2 P (transition P node0Facts node2Facts (0, 8)
      [.forward .north 0 8 1 9]
      (by decide) (by decide) h he)
  · exact node3 P (transition P node0Facts node3Facts (0, 5)
      [.forward .east 0 5 4 9, .forward .north 0 5 1 6, .forward .north 1 6 2 7]
      (by decide) (by decide) h he)
  · exact node5 P (transition P node0Facts node5Facts (0, 6)
      [.forward .north 0 6 1 7]
      (by decide) (by decide) h he)
  · exact node9 P (transition P node0Facts node9Facts (0, 3)
      [.forward .east 0 3 4 7]
      (by decide) (by decide) h he)
  · exact node13 P (transition P node0Facts node13Facts (0, 2)
      [.forward .east 0 2 4 6, .forward .north 0 2 1 3, .forward .north 4 6 5 7]
      (by decide) (by decide) h he)
  · exact node10 P (transition P node0Facts node10Facts (0, 1)
      [.forward .east 0 1 4 5, .forward .east 4 5 8 9, .forward .north 0 1 1 2,
       .forward .north 1 2 2 3, .forward .north 4 5 5 6, .forward .north 5 6 6 7, .trans 0 1 2,
       .trans 0 2 3, .trans 4 5 6, .trans 4 6 7]
      (by decide) (by decide) h he)
  · exact node1 P (transition P node0Facts node1Facts (4, 8)
      [.reverse .east 0 4 4 8, .forward .north 0 4 1 5, .forward .north 1 5 2 6,
       .forward .north 2 6 3 7, .forward .north 4 8 5 9, .trans 0 4 8, .trans 1 5 9]
      (by decide) (by decide) h he)
  · exact node3 P (transition P node0Facts node3Facts (4, 9)
      [.reverse .east 0 5 4 9, .forward .north 0 5 1 6, .forward .north 1 6 2 7]
      (by decide) (by decide) h he)
  · exact node13 P (transition P node0Facts node13Facts (4, 6)
      [.reverse .east 0 2 4 6, .forward .north 0 2 1 3, .forward .north 4 6 5 7]
      (by decide) (by decide) h he)
  · exact node9 P (transition P node0Facts node9Facts (4, 7)
      [.reverse .east 0 3 4 7]
      (by decide) (by decide) h he)
  · exact node14 P (transition P node0Facts node14Facts (4, 3)
      [.forward .east 3 4 7 8]
      (by decide) (by decide) h he)
  · exact node17 P (transition P node0Facts node17Facts (4, 2)
      [.forward .east 2 4 6 8, .forward .north 2 4 3 5, .forward .north 6 8 7 9]
      (by decide) (by decide) h he)
  · exact node18 P (transition P node0Facts node18Facts (4, 1)
      [.forward .east 1 4 5 8, .forward .north 1 4 2 5, .forward .north 2 5 3 6,
       .forward .north 5 8 6 9, .trans 2 5 8, .trans 3 6 9]
      (by decide) (by decide) h he)
  · exact node10 P (transition P node0Facts node10Facts (4, 5)
      [.reverse .east 0 1 4 5, .forward .east 4 5 8 9, .forward .north 0 1 1 2,
       .forward .north 1 2 2 3, .forward .north 4 5 5 6, .forward .north 5 6 6 7, .trans 0 1 2,
       .trans 0 2 3, .trans 4 5 6, .trans 4 6 7]
      (by decide) (by decide) h he)
  · exact node10 P (transition P node0Facts node10Facts (8, 9)
      [.reverse .east 4 5 8 9, .forward .north 4 5 5 6, .forward .north 5 6 6 7, .trans 4 5 6,
       .trans 4 6 7, .reverse .east 0 1 4 5, .reverse .east 0 2 4 6, .reverse .east 0 3 4 7]
      (by decide) (by decide) h he)
  · exact node17 P (transition P node0Facts node17Facts (8, 6)
      [.reverse .east 2 4 6 8, .forward .north 2 4 3 5, .forward .north 6 8 7 9]
      (by decide) (by decide) h he)
  · exact node14 P (transition P node0Facts node14Facts (8, 7)
      [.reverse .east 3 4 7 8]
      (by decide) (by decide) h he)
  · exact node19 P (transition P node0Facts node19Facts (8, 3) [] (by decide) (by decide) h he)
  · exact node22 P (transition P node0Facts node22Facts (8, 2)
      [.forward .north 2 8 3 9]
      (by decide) (by decide) h he)
  · exact node23 P (transition P node0Facts node23Facts (8, 1)
      [.forward .north 1 8 2 9]
      (by decide) (by decide) h he)
  · exact node18 P (transition P node0Facts node18Facts (8, 5)
      [.reverse .east 1 4 5 8, .forward .north 1 4 2 5, .forward .north 2 5 3 6,
       .forward .north 5 8 6 9, .trans 2 5 8, .trans 3 6 9]
      (by decide) (by decide) h he)
  · exact node18 P (transition P node0Facts node18Facts (9, 6)
      [.reverse .east 2 5 6 9, .reverse .north 1 4 2 5, .forward .north 2 5 3 6,
       .reverse .north 5 8 6 9, .trans 2 5 8, .trans 3 6 9]
      (by decide) (by decide) h he)
  · exact node17 P (transition P node0Facts node17Facts (9, 7)
      [.reverse .east 3 5 7 9, .reverse .north 2 4 3 5, .reverse .north 6 8 7 9]
      (by decide) (by decide) h he)
  · exact node22 P (transition P node0Facts node22Facts (9, 3)
      [.reverse .north 2 8 3 9]
      (by decide) (by decide) h he)
  · exact node23 P (transition P node0Facts node23Facts (9, 2)
      [.reverse .north 1 8 2 9]
      (by decide) (by decide) h he)
  · exact node2 P (transition P node0Facts node2Facts (9, 1)
      [.reverse .north 0 8 1 9]
      (by decide) (by decide) h he)
  · exact node10 P (transition P node0Facts node10Facts (5, 6)
      [.reverse .east 1 2 5 6, .reverse .north 0 1 1 2, .forward .north 1 2 2 3,
       .reverse .north 4 5 5 6, .forward .north 5 6 6 7, .trans 0 1 2, .trans 0 2 3,
       .trans 4 5 6, .trans 4 6 7, .forward .east 4 5 8 9]
      (by decide) (by decide) h he)
  · exact node17 P (transition P node0Facts node17Facts (5, 3)
      [.forward .east 3 5 7 9, .reverse .north 2 4 3 5, .reverse .north 6 8 7 9]
      (by decide) (by decide) h he)
  · exact node18 P (transition P node0Facts node18Facts (5, 2)
      [.forward .east 2 5 6 9, .reverse .north 1 4 2 5, .forward .north 2 5 3 6,
       .reverse .north 5 8 6 9, .trans 2 5 8, .trans 3 6 9]
      (by decide) (by decide) h he)
  · exact node1 P (transition P node0Facts node1Facts (5, 1)
      [.forward .east 1 5 5 9, .reverse .north 0 4 1 5, .forward .north 1 5 2 6,
       .forward .north 2 6 3 7, .reverse .north 4 8 5 9, .trans 0 4 8, .trans 1 5 9]
      (by decide) (by decide) h he)
  · exact node10 P (transition P node0Facts node10Facts (6, 7)
      [.reverse .east 2 3 6 7, .reverse .north 1 2 2 3, .reverse .north 5 6 6 7, .trans 1 2 3,
       .trans 5 6 7, .reverse .north 0 1 1 2, .reverse .north 0 2 1 3, .reverse .north 4 5 5 6,
       .reverse .north 4 6 5 7, .trans 0 1 3, .trans 4 5 7, .forward .east 4 5 8 9]
      (by decide) (by decide) h he)
  · exact node18 P (transition P node0Facts node18Facts (6, 3)
      [.reverse .north 2 5 3 6, .forward .east 2 5 6 9, .reverse .north 1 4 2 5,
       .reverse .north 5 8 6 9, .trans 2 5 8, .trans 3 6 9]
      (by decide) (by decide) h he)
  · exact node1 P (transition P node0Facts node1Facts (6, 2)
      [.reverse .north 1 5 2 6, .forward .north 2 6 3 7, .forward .east 1 5 5 9,
       .reverse .north 0 4 1 5, .reverse .north 4 8 5 9, .trans 0 4 8, .trans 1 5 9]
      (by decide) (by decide) h he)
  · exact node3 P (transition P node0Facts node3Facts (6, 1)
      [.reverse .north 0 5 1 6, .forward .north 1 6 2 7, .forward .east 0 5 4 9]
      (by decide) (by decide) h he)
  · exact node1 P (transition P node0Facts node1Facts (7, 3)
      [.reverse .north 2 6 3 7, .reverse .north 1 5 2 6, .forward .east 1 5 5 9,
       .reverse .north 0 4 1 5, .reverse .north 4 8 5 9, .trans 0 4 8, .trans 1 5 9]
      (by decide) (by decide) h he)
  · exact node3 P (transition P node0Facts node3Facts (7, 2)
      [.reverse .north 1 6 2 7, .reverse .north 0 5 1 6, .forward .east 0 5 4 9]
      (by decide) (by decide) h he)
  · exact node5 P (transition P node0Facts node5Facts (7, 1)
      [.reverse .north 0 6 1 7]
      (by decide) (by decide) h he)
  · exact node10 P (transition P node0Facts node10Facts (3, 2)
      [.forward .east 2 3 6 7, .reverse .north 1 2 2 3, .reverse .north 5 6 6 7, .trans 1 2 3,
       .trans 5 6 7, .reverse .north 0 1 1 2, .reverse .north 0 2 1 3, .reverse .north 4 5 5 6,
       .reverse .north 4 6 5 7, .trans 0 1 3, .trans 4 5 7, .forward .east 4 5 8 9]
      (by decide) (by decide) h he)
  · exact node13 P (transition P node0Facts node13Facts (3, 1)
      [.forward .east 1 3 5 7, .reverse .north 0 2 1 3, .reverse .north 4 6 5 7]
      (by decide) (by decide) h he)
  · exact node10 P (transition P node0Facts node10Facts (2, 1)
      [.forward .east 1 2 5 6, .reverse .north 0 1 1 2, .forward .north 1 2 2 3,
       .reverse .north 4 5 5 6, .forward .north 5 6 6 7, .trans 0 1 2, .trans 0 2 3,
       .trans 4 5 6, .trans 4 6 7, .forward .east 4 5 8 9]
      (by decide) (by decide) h he)
-- END GENERATED CERTIFICATE

/-- Any labeling of the four-cell patch satisfying its edge constraints forces a cycle of
length 4, 8, or 16, even if the labels repeat. -/
theorem ofPatch (P : Patch G U V F) : HasDyadicCycle G :=
  node0 P (by simp [holds, node0Facts])

/-- Label `(i,j)` by `U^i(V^j x)` on the four-cell patch. -/
private def labels (U V : I → I) (x : I) : Cell → I :=
  ![x, V x, V (V x), V (V (V x)), U x, U (V x), U (V (V x)), U (V (V (V x))),
    U (U x), U (U (V x))]

/-- Four pointwise commutation equations among three distinct matchings suffice for a cycle
of length 4, 8, or 16 in any graph containing those matchings. -/
theorem ofLocalCommutation {G : SimpleGraph W} (U V : I → I)
    (hU : Function.Injective U) (hV : Function.Injective V)
    (hidU : ∀ i, i ≠ U i) (hidV : ∀ i, i ≠ V i) (hUV : ∀ i, U i ≠ V i)
    (left right : I → W) (hl : Function.Injective left) (hr : Function.Injective right)
    (hd : ∀ i j, left i ≠ right j)
    (edgeId : ∀ i, G.Adj (left i) (right i)) (edgeU : ∀ i, G.Adj (left i) (right (U i)))
    (edgeV : ∀ i, G.Adj (left i) (right (V i))) (x : I)
    (hx : U (V x) = V (U x)) (hxv : U (V (V x)) = V (U (V x)))
    (hxvv : U (V (V (V x))) = V (U (V (V x))))
    (hxu : U (V (U x)) = V (U (U x))) : HasDyadicCycle G := by
  apply ofPatch (F := labels U V x)
  refine ⟨hU, hV, hidU, hidV, hUV, ?_, ?_, left, right, hl, hr, hd, ?_⟩
  · intro i j h
    simp only [shiftEdges, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> rfl
  · intro i j h
    simp only [shiftEdges, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · rfl
    · rfl
    · rfl
    · exact hx
    · exact hxv
    · exact hxvv
    · exact (congrArg U hx).trans hxu
  · rintro i j (rfl | rfl | rfl)
    · exact edgeId _
    · exact edgeU i
    · exact edgeV i

/-- The local commutation theorem for the graph formed by the three matching maps. -/
theorem graph0_ofLocalCommutation (U V : I → I)
    (hU : Function.Injective U) (hV : Function.Injective V)
    (hidU : ∀ i, i ≠ U i) (hidV : ∀ i, i ≠ V i) (hUV : ∀ i, U i ≠ V i) (x : I)
    (hx : U (V x) = V (U x)) (hxv : U (V (V x)) = V (U (V x)))
    (hxvv : U (V (V (V x))) = V (U (V (V x))))
    (hxu : U (V (U x)) = V (U (U x))) : HasDyadicCycle (graph0 U V) :=
  ofLocalCommutation U V hU hV hidU hidV hUV (false, ·) (true, ·)
    (fun _ _ e => Prod.mk.inj e |>.2) (fun _ _ e => Prod.mk.inj e |>.2)
    (by simp) (fun _ => Or.inl rfl) (fun _ => Or.inr (Or.inl rfl)) (fun _ => Or.inr (Or.inr rfl))
    x hx hxv hxvv hxu

/-- Three distinct shifts give a 4-, 8-, or 16-cycle in an abelian Haar graph. -/
theorem abelianHaar {A : Type*} [AddCommGroup A] (u v : A)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) : HasDyadicCycle (Erdos64Haar.graph u v) := by
  let U (x : A) := x + u
  let V (x : A) := x + v
  have hU : Function.Injective U := fun _ _ h => add_right_cancel h
  have hV : Function.Injective V := fun _ _ h => add_right_cancel h
  have hnz (w : A) (hw : w ≠ 0) (x : A) : x ≠ x + w := by
    intro h
    have hz : x + w = x + 0 := by simpa using h.symm
    exact hw (add_left_cancel hz)
  have hUV (x : A) : U x ≠ V x := fun h => huv (add_left_cancel h)
  have commute (x : A) : U (V x) = V (U x) := by
    dsimp [U, V]
    ac_rfl
  change HasDyadicCycle (graph0 U V)
  exact graph0_ofLocalCommutation U V hU hV (hnz u hu) (hnz v hv) hUV 0 (commute 0)
    (commute (V 0)) (commute (V (V 0))) (commute (U 0))

open Classical in
/-- Avoiding all three dyadic lengths forces noncommutation at at least one fourth of the labels. -/
theorem many_noncommuting_labels [Fintype I] (U V : Equiv.Perm I)
    (hidU : ∀ i, i ≠ U i) (hidV : ∀ i, i ≠ V i) (hUV : ∀ i, U i ≠ V i)
    (avoid : ¬ HasDyadicCycle (graph0 U V)) :
    Fintype.card I ≤ 4 * Fintype.card {i // ¬ Erdos64Defects.commutesAt U V i} := by
  apply Erdos64Defects.four_sites U V
  rintro x ⟨hx, hxv, hxvv, hxu⟩
  exact avoid (graph0_ofLocalCommutation U V U.injective V.injective hidU hidV hUV
    x hx hxv hxvv hxu)

end Erdos64Rectangle
