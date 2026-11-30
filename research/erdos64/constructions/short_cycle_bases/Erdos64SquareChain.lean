import Erdos64ShortTheta

/-!
The three-square obstruction from the square-factor argument. All numeric
tests use the established cycle windows for actual embedded cell circuits.
-/
namespace Erdos64SquareChain

open SimpleGraph Erdos64CellTemplates Erdos64ConcreteExpansion Erdos64ShortTheta

abbrev SquareKinds := Fin 4 → Kind

private def leftCorner (i : Fin 4) : Fin 8 := i.castAdd 4
private def rightCorner (i : Fin 4) : Fin 8 := i.natAdd 4

private def otherEnd (adjacent : Bool) : Fin 4 := if adjacent then 1 else 2

/-- Squares 0–3 and 4–7 with two joining edges. The Boolean parameters
say whether the two used corners in each square are adjacent. -/
def pairedSquares (leftAdjacent rightAdjacent : Bool) : Edges 8 :=
  [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),
    (0,4),(leftCorner (otherEnd leftAdjacent), rightCorner (otherEnd rightAdjacent))]

private def arc (adjacent alternate : Bool) : List (Fin 4) :=
  if adjacent then
    if alternate then [0,3,2,1] else [0,1]
  else
    if alternate then [0,3,2] else [0,1,2]

private def crossing (a b x y : Bool) : List (Fin 8) :=
  (arc a x).map leftCorner ++ ((arc b y).reverse.map rightCorner)

private def crossingKinds (a b x y : Bool) (left right : SquareKinds) : List Kind :=
  (arc a x).map left ++ ((arc b y).reverse.map right)

private theorem crossing_nodup : ∀ a b x y : Bool, (crossing a b x y).Nodup := by
  decide +kernel

private theorem crossing_long : ∀ a b x y : Bool, 3 ≤ (crossing a b x y).length := by
  decide +kernel

private theorem crossing_edges : ∀ a b x y : Bool,
    ∀ j : Fin (crossing a b x y).length,
      EdgeIn (pairedSquares a b) ((crossing a b x y).get j) ((crossing a b x y).get (next j)) := by
  decide +kernel

private theorem square_left_edges : ∀ a b : Bool, ∀ j : Fin 4,
    EdgeIn (pairedSquares a b) (leftCorner j) (leftCorner (next j)) := by
  decide +kernel

private theorem square_right_edges : ∀ a b : Bool, ∀ j : Fin 4,
    EdgeIn (pairedSquares a b) (rightCorner j) (rightCorner (next j)) := by
  decide +kernel

private def allowed : Fin 16 → SquareKinds :=
  ![![0,0,0,1], ![0,0,1,0], ![0,1,0,0], ![1,0,0,0],
    ![0,1,1,3], ![0,1,3,1], ![0,3,1,1],
    ![1,0,1,3], ![1,0,3,1], ![1,1,0,3], ![1,1,3,0], ![1,3,0,1], ![1,3,1,0],
    ![3,0,1,1], ![3,1,0,1], ![3,1,1,0]]

private theorem vector4 (s : SquareKinds) : (![s 0,s 1,s 2,s 3] : SquareKinds) = s := by
  funext i
  fin_cases i <;> rfl

private theorem allowed_exhausts (s : SquareKinds) (h : SquarePattern [s 0,s 1,s 2,s 3]) :
    ∃ i : Fin 16, s = allowed i := by
  have table : ∀ a b c d : Kind, SquarePattern [a,b,c,d] →
      ∃ i : Fin 16, ∀ j : Fin 4, (![a,b,c,d] : SquareKinds) j = allowed i j := by
    decide +kernel
  obtain ⟨i,hi⟩ := table _ _ _ _ h
  exact ⟨i, (vector4 s).symm.trans (funext hi)⟩

/-- An avoiding two-edge join requires a unique triangle in a square
of three singletons. For adjacent corners the triangle is off the join.
For opposite corners it is on the join. -/
def Required (adjacent : Bool) (s : SquareKinds) : Prop :=
  if adjacent then
    s 0 = 0 ∧ s 1 = 0 ∧ ((s 2 = 1 ∧ s 3 = 0) ∨ (s 2 = 0 ∧ s 3 = 1))
  else
    s 1 = 0 ∧ s 3 = 0 ∧ ((s 0 = 1 ∧ s 2 = 0) ∨ (s 0 = 0 ∧ s 2 = 1))

instance (adjacent : Bool) (s : SquareKinds) : Decidable (Required adjacent s) :=
  inferInstanceAs (Decidable (if adjacent then _ ∧ _ ∧ (_ ∨ _) else _ ∧ _ ∧ (_ ∨ _)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem paired_table :
    ∀ a b : Bool, ∀ i j : Fin 16,
      (∃ x y : Bool, Forced (crossingKinds a b x y (allowed i) (allowed j))) ∨
        (a ≠ b ∧ Required a (allowed i) ∧ Required b (allowed j)) := by
  decide +kernel

variable {I V : Type*} {B : SimpleGraph I} {G : SimpleGraph V}

private theorem square_pattern (e : Expansion B G) (avoid : ¬ HasForbidden G)
    {a b : Bool} (v : Fin 8 ↪ I) (h : Realizes B v (pairedSquares a b))
    (s : Fin 4 → Fin 8) (one_to_one : Function.Injective s)
    (edges : ∀ j, EdgeIn (pairedSquares a b) (s j) (s (next j))) :
    SquarePattern [e.kind (v (s 0)), e.kind (v (s 1)), e.kind (v (s 2)), e.kind (v (s 3))] := by
  have listed : [v (s 0), v (s 1), v (s 2), v (s 3)].Nodup := by
    have distinct : ([0,1,2,3] : List (Fin 4)).Nodup := by decide +kernel
    simpa only [List.map_cons, List.map_nil, Function.comp_apply] using
      List.Nodup.map (v.injective.comp one_to_one) distinct
  exact square_pattern_of_edges e avoid _ _ _ _ listed
    (h (edges 0)) (h (edges 1)) (h (edges 2)) (h (edges 3))

/-- The exact local restriction on two edges between two disjoint squares
in the base of a five-cell expansion. -/
theorem paired_squares_pattern (e : Expansion B G) (avoid : ¬ HasForbidden G)
    (a b : Bool) (v : Fin 8 ↪ I) (h : Realizes B v (pairedSquares a b)) :
    a ≠ b ∧ Required a (fun i => e.kind (v (leftCorner i))) ∧
      Required b (fun i => e.kind (v (rightCorner i))) := by
  let left : SquareKinds := fun i => e.kind (v (leftCorner i))
  let right : SquareKinds := fun i => e.kind (v (rightCorner i))
  have hl := square_pattern e avoid v h leftCorner (by decide +kernel) (square_left_edges a b)
  have hr := square_pattern e avoid v h rightCorner (by decide +kernel) (square_right_edges a b)
  obtain ⟨i,hi⟩ := allowed_exhausts left hl
  obtain ⟨j,hj⟩ := allowed_exhausts right hr
  rcases paired_table a b i j with ⟨x,y,force⟩ | pattern
  · have no := no_forced_circuit e avoid h (crossing a b x y).get
      (crossing_nodup a b x y).injective_get (crossing_long a b x y) (crossing_edges a b x y)
    have mapped :
        List.ofFn (fun t => e.kind (v ((crossing a b x y).get t))) =
          crossingKinds a b x y left right := by
      change List.ofFn ((fun t : Fin 8 => e.kind (v t)) ∘ (crossing a b x y).get) = _
      rw [← List.map_ofFn, List.ofFn_get]
      simp only [crossingKinds, crossing, List.map_append, List.map_map, Function.comp_def, left, right]
    rw [mapped, hi, hj] at no
    exact False.elim (no force)
  · change a ≠ b ∧ Required a left ∧ Required b right
    simpa only [hi,hj] using pattern

private def rotateMiddle (adjacent : Bool) : Fin 4 → Fin 4 :=
  if adjacent then ![2,3,0,1] else ![1,2,3,0]

private def leftPair : Fin 8 ↪ Fin 12 := ⟨Fin.castAdd 4, by decide +kernel⟩

private def rightPairMap (adjacent : Bool) (i : Fin 8) : Fin 12 :=
  if h : i.val < 4 then (rotateMiddle adjacent (i.castLT h)).castAdd 8 else i.natAdd 4

private theorem rightPair_injective : ∀ adjacent : Bool, Function.Injective (rightPairMap adjacent) := by
  decide +kernel

private def rightPair (adjacent : Bool) : Fin 8 ↪ Fin 12 :=
  ⟨rightPairMap adjacent, rightPair_injective adjacent⟩

private def mapEdges {n m : ℕ} (f : Fin n ↪ Fin m) (edges : Edges n) : Edges m :=
  edges.map fun p => (f p.1, f p.2)

/-- Three vertex-disjoint squares with two joining edges on each side of
the middle square. The right embedding uses the complementary corner pair. -/
def squareChain (middle left right : Bool) : Edges 12 :=
  mapEdges leftPair (pairedSquares middle left) ++
    mapEdges (rightPair middle) (pairedSquares middle right)

private theorem mapped_realizes {n m : ℕ} {v : Fin m ↪ I} {s : Edges n} {t : Edges m}
    (f : Fin n ↪ Fin m) (h : Realizes B v t) (hs : ∀ p ∈ mapEdges f s, p ∈ t) :
    Realizes B (f.trans v) s := by
  intro i j arcIn
  exact h (arcIn.imp (fun ha => hs _ (List.mem_map_of_mem ha))
    (fun ha => hs _ (List.mem_map_of_mem ha)))

private theorem central_left :
    ∀ i : Fin 4, leftPair (leftCorner i) = i.castAdd 8 := by
  decide +kernel

private theorem central_right :
    ∀ adjacent : Bool, ∀ i : Fin 4,
      rightPair adjacent (leftCorner i) = (rotateMiddle adjacent i).castAdd 8 := by
  decide +kernel

private theorem inconsistent_pairs (adjacent : Bool) (s : SquareKinds) :
    Required adjacent s → Required adjacent (fun i => s (rotateMiddle adjacent i)) → False := by
  have table : ∀ adjacent : Bool, ∀ a b c d : Kind,
      Required adjacent ![a,b,c,d] →
      Required adjacent (fun i => (![a,b,c,d] : SquareKinds) (rotateMiddle adjacent i)) → False := by
    decide +kernel
  simpa only [vector4] using table adjacent (s 0) (s 1) (s 2) (s 3)

/-- Three disjoint squares joined in a chain by two edges on each link
force a cycle of length 4, 8, 16 or 32 in any concrete five-cell expansion. -/
theorem square_chain_forces (e : Expansion B G) (middle left right : Bool) (v : Fin 12 ↪ I)
    (h : Realizes B v (squareChain middle left right)) : HasForbidden G := by
  by_contra avoid
  have hleft : Realizes B (leftPair.trans v) (pairedSquares middle left) :=
    mapped_realizes leftPair h fun _ mem => List.mem_append_left _ mem
  have hright : Realizes B ((rightPair middle).trans v) (pairedSquares middle right) :=
    mapped_realizes (rightPair middle) h fun _ mem => List.mem_append_right _ mem
  let middleKinds : SquareKinds := fun i => e.kind (v (i.castAdd 8))
  have first := (paired_squares_pattern e avoid middle left _ hleft).2.1
  have second := (paired_squares_pattern e avoid middle right _ hright).2.1
  exact inconsistent_pairs middle middleKinds
    (by simpa only [Function.Embedding.coe_trans, Function.comp_apply, central_left, middleKinds] using first)
    (by simpa only [Function.Embedding.coe_trans, Function.comp_apply, central_right, middleKinds] using second)

#print axioms paired_squares_pattern
#print axioms square_chain_forces

end Erdos64SquareChain
