import SnakeFaces
import SnakeForestFast

/-! A reachable 30-edge normalized prefix with twenty available vertices.
A certified four-face sum reduces the remaining capacity to nineteen. -/
namespace SnakePruneSample

open SevenSnake SnakeForest SnakeFaces SnakeForestFast
open SimpleGraph SnakeInBox

def state : State := (7,92,89718508714346702458596638441590489087)
def blockedMask : Nat := 110986156646905356425057551406076002303
def axes : List Nat := [0,1,2,0,3,1,0,4,1,2,0,1,5,0,3,1,0,2,1,4,0,6,2,0,1,5,4,2,3,1]
def domain : List Nat := [0,546,11392,35600,35840,35968,42112,44032,44160,55296]

def checkMask (m : Nat) : Bool :=
  checkRecurrence upper witness m &&
    (witness m).all (fun i => domain.contains (removeBit m i))

private theorem audited : domain.all checkMask = true := by decide +kernel

private theorem audited_mask (m : Nat) (h : m ∈ domain) :
    checkMask m = true := List.all_eq_true.mp audited m h

theorem localBound {m : Nat} (recorded : m ∈ domain) {A : Finset Cell}
    (sub : A ⊆ vertices m) (order : Ordered adjacent A) : A.card ≤ upper m := by
  apply recurrence_sound_on (domain := fun n => n ∈ domain) blocked _ _ recorded sub order
  · intro n h
    exact (Bool.and_eq_true_iff.mp (audited_mask n h)).1
  · intro n h i member
    have all := (Bool.and_eq_true_iff.mp (audited_mask n h)).2
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i member)

private theorem wanted : ∀ face : Face, contiguous.available blockedMask face ∈ domain := by
  decide +kernel

private theorem nineteen : bound contiguous upper blockedMask = 19 := by decide +kernel

theorem fixed_bound {a b : Vtx} (p : (Hypercube 7).Walk a b) (hp : p.IsPath)
    (induced : p.toSubgraph.IsInduced) (f : Frame) (free : TailAvailable p f blockedMask) :
    p.length ≤ 19 := by
  rw [← nineteen]
  apply mask_bound_sound contiguous upper blockedMask _ p hp induced f free
  intro face choices sub order
  exact localBound (wanted face) sub order

def chosenBound (ban : Nat) : Nat := if ban = blockedMask then 19 else 128

theorem chosenBound_sound : BoundsAvailable chosenBound := by
  intro a b p hp induced f ban free
  unfold chosenBound
  split
  · next same =>
    subst ban
    exact fixed_bound p hp induced f free
  · have number : Fintype.card Vtx = 128 := by decide +kernel
    exact (hp.length_lt.trans_eq number).le

def move (s : State) (axis : Nat) : Option State :=
  let (u,x,ban) := s
  let y := x ^^^ (2^axis)
  if axis < min 7 (u+1) ∧ ban.testBit y = false then
    some (max u (axis+1), y, ban ||| SevenSnake.star x)
  else none

private theorem move_mem {s t : State} {axis : Nat} (ok : move s axis = some t) :
    t ∈ next s := by
  obtain ⟨u,x,ban⟩ := s
  simp only [move] at ok
  split at ok
  · next success =>
    cases ok
    exact List.mem_filterMap.mpr ⟨axis,List.mem_range.mpr success.1,by simp [success.2]⟩
  · cases ok

def follow : List Nat → State → Option State
  | [], s => some s
  | i::is, s => (move s i).bind (follow is)

theorem follow_sound {moves : List Nat} {start finish : State}
    (ok : follow moves start = some finish) : finish ∈ fringe moves.length start := by
  induction moves generalizing start with
  | nil =>
    cases ok
    simp [fringe]
  | cons i is ih =>
    simp only [follow] at ok
    cases event : move start i with
    | none => simp [event] at ok
    | some t =>
      simp [event] at ok
      exact List.mem_flatMap.mpr ⟨t,move_mem event,ih ok⟩

theorem reachable : state ∈ fringe 30 rootState :=
  follow_sound (moves := axes) (by decide +kernel : follow axes rootState = some state)

theorem free_count_allows_state : freeGate 20 state = true := by decide +kernel

theorem forest_excludes_state : dfsWith (boundGate chosenBound) 21 state = false := by
  decide +kernel

#print axioms fixed_bound
#print axioms forest_excludes_state

end SnakePruneSample
