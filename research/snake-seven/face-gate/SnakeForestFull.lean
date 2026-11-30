import ForestAudit00
import ForestAudit01
import ForestAudit02
import ForestAudit03
import ForestAudit04
import ForestAudit05
import ForestAudit06
import ForestAudit07
import ForestAudit08
import ForestAudit09
import ForestAudit10
import ForestAudit11
import ForestAudit12
import ForestAudit13
import ForestAudit14
import ForestAudit15

import SnakeFaces

/-! Combine all checked blocks into a verified complete face table. -/
namespace SnakeForestFull

open SnakeForest SnakeForestFast SnakeFaces SevenSnake

theorem checked_block (index : Nat) (lt : index < 256) : block index = true := by
  have sections (sectionIndex : Nat) (range : sectionIndex < 16) :
      (List.range 16).all (fun i => block (16*sectionIndex+i)) = true := by
    interval_cases sectionIndex
    · exact ForestAudit00.checked
    · exact ForestAudit01.checked
    · exact ForestAudit02.checked
    · exact ForestAudit03.checked
    · exact ForestAudit04.checked
    · exact ForestAudit05.checked
    · exact ForestAudit06.checked
    · exact ForestAudit07.checked
    · exact ForestAudit08.checked
    · exact ForestAudit09.checked
    · exact ForestAudit10.checked
    · exact ForestAudit11.checked
    · exact ForestAudit12.checked
    · exact ForestAudit13.checked
    · exact ForestAudit14.checked
    · exact ForestAudit15.checked

  have within : index / 16 < 16 := Nat.div_lt_of_lt_mul lt
  have row : index % 16 < 16 := Nat.mod_lt _ (by decide)
  have result := List.all_eq_true.mp (sections (index/16) within) _ (List.mem_range.mpr row)
  rwa [Nat.div_add_mod] at result

theorem recurrence_valid (mask : Nat) (limit : mask < 65536) :
    checkRecurrence upper witness mask = true := by
  have blockLimit : mask / 256 < 256 := Nat.div_lt_of_lt_mul limit
  have idxLimit : mask % 256 < 256 := Nat.mod_lt _ (by decide)
  have checked := checked_block (mask/256) blockLimit
  unfold block at checked
  have result := List.all_eq_true.mp checked _ (List.mem_range.mpr idxLimit)
  rwa [Nat.div_add_mod] at result

theorem full_four_cube_bound {A : Finset Cell}
    (sub : A ⊆ vertices 65535) (order : Ordered adjacent A) : A.card ≤ 8 := by
  have upperBound := recurrence_sound_below blocked recurrence_valid (mask := 65535) (by decide) sub order
  have computed : upper 65535 = 8 := by decide +kernel
  rwa [computed] at upperBound

theorem four_cube_eight :
    ∃ A : Finset Cell, A ⊆ vertices 65535 ∧ Ordered adjacent A ∧ A.card = 8 := by
  refine ⟨vertices 38505, by decide +kernel, ?_, by decide +kernel⟩
  refine ⟨Fin.val, (fun _ _ _ _ equal => Fin.ext equal), ?_⟩
  have independent : ∀ i ∈ vertices 38505, ∀ j ∈ vertices 38505, ¬ adjacent i j := by
    decide +kernel
  intro i hi j hj edge
  exact (independent i hi j hj edge).elim

theorem certified (layout : FaceLayout) : BoundsAvailable (bound layout upper) := by
  intro a b p hp induced f ban available
  apply mask_bound_sound layout upper ban _ p hp induced f available
  intro face A sub order
  exact recurrence_sound_below blocked recurrence_valid (layout.bounded _ _) sub order

theorem gate_certified (layout : FaceLayout) : GateSound (boundGate (bound layout upper)) :=
  boundGate_sound (certified layout)


#print axioms full_four_cube_bound
#print axioms four_cube_eight
#print axioms gate_certified

end SnakeForestFull
