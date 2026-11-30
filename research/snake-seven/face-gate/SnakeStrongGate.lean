import SnakeForestFull
import SnakeComponents
import SnakeFaceLayouts

/-! The three face partitions and checked reachable-component restriction give a
kernel-certified gate that may be used in the seven-cube suffix checker. -/
namespace SnakeStrongGate

open SevenSnake SnakeFaces SnakeFaceLayouts SnakeComponents
open SnakeForestFast

def allFaceBounds (mask : Nat) : Nat :=
  min (bound contiguous upper mask) (min (bound second upper mask) (bound third upper mask))

theorem allFaceBounds_sound : BoundsAvailable allFaceBounds := by
  intro a b p hp induced f mask allowed
  apply Nat.le_min.mpr
  refine ⟨SnakeForestFull.certified contiguous p hp induced f mask allowed, ?_⟩
  exact Nat.le_min.mpr ⟨SnakeForestFull.certified second p hp induced f mask allowed,
    SnakeForestFull.certified third p hp induced f mask allowed⟩

def strongGate : Gate := fun k s =>
  freeGate k s && boundGate allFaceBounds k s &&
    componentGate 128 (bound contiguous upper) k s

theorem strongGate_sound : GateSound strongGate := by
  intro a b p hp induced f u mask k available enough
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
  · exact freeGate_sound p hp induced f u mask k available enough
  · exact boundGate_sound allFaceBounds_sound p hp induced f u mask k available enough
  · exact componentGate_sound 128 _ (SnakeForestFull.certified contiguous) p hp induced f u mask k available enough

#print axioms strongGate_sound

end SnakeStrongGate
