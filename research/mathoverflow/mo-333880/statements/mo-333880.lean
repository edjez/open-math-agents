import Mathlib

/-!
# Weight spaces of a complex supermodule inherit the parity grading

Source: https://mathoverflow.net/questions/333880
Credit: @edjez

Write the underlying graded module as its even and odd summands. An even
Cartan element acts by a pair of endomorphisms. For a weight μ, its simultaneous
eigenspace splits as the even weight space times the odd weight space. This is
the grading used in the difference of dimensions defining the supercharacter.
The argument applies to any family of even endomorphisms.
-/
namespace OMA.S_mo_333880

def weightSpace {H V : Type*} [AddCommGroup V] [Module ℂ V]
    (action : H → Module.End ℂ V) (μ : H → ℂ) : Submodule ℂ V :=
  ⨅ h, Module.End.eigenspace (action h) (μ h)

theorem main : ∀ {H E O : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup O] [Module ℂ O]
    (even : H → Module.End ℂ E) (odd : H → Module.End ℂ O) (μ : H → ℂ),
    weightSpace (fun h => (even h).prodMap (odd h)) μ =
      (weightSpace even μ).prod (weightSpace odd μ) := by
  sorry

end OMA.S_mo_333880
