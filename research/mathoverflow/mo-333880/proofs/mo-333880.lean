import OMAStatements.S_mo_333880
import Mathlib

-- Credit: @edjez
theorem OMA.solution : type_of% @OMA.S_mo_333880.main := by
  intro H E O _ _ _ _ even odd μ
  ext ⟨e, o⟩
  simp [OMA.S_mo_333880.weightSpace, forall_and]
