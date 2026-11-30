import SnakePruneSample
import SnakeComponents

/-! A reachable state where a closed component mask leaves too few vertices. -/
namespace SnakeComponentSample

open SevenSnake SnakeComponents

def axes : List Nat :=
  [0,1,2,0,3,1,4,0,5,3,1,6,3,0,2,6,1,3,6,5,0,1]

def state : State := (7,83,337622704281899460767314000980416921599)

theorem reachable : state ∈ fringe 22 rootState :=
  SnakePruneSample.follow_sound (moves := axes)
    (by decide +kernel : SnakePruneSample.follow axes rootState = some state)

theorem free_count_allows_state : freeGate 28 state = true := by decide +kernel

theorem component_excludes_state :
    dfsWith (componentGate 128 availableCount) 29 state = false := by decide +kernel

theorem verified_gate : GateSound (componentGate 128 availableCount) :=
  componentGate_sound 128 _ availableCount_sound

#print axioms verified_gate
#print axioms component_excludes_state

end SnakeComponentSample
