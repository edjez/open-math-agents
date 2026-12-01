import Mathlib

/-!
# Vanishing of the ordinary derived transpose (MO 509802)

For an arrow d and a contravariant functor F preserving zero maps, take the
cokernel of F(d). Its left Kan extension along the opposite cokernel functor
is the zero functor. Taking F to be the module dual gives the ordinary case
of the question, including over a noncommutative ring.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace DerivedTranspose

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [HasCokernels C]
variable {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [HasCokernels D]

/-- Apply a contravariant functor to both sides of a commutative square. -/
def dualArrow (F : Cᵒᵖ ⥤ D) : (Arrow C)ᵒᵖ ⥤ Arrow D where
  obj A := Arrow.mk (F.map A.unop.hom.op)
  map f := Arrow.homMk (F.map f.unop.right.op) (F.map f.unop.left.op) (by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Quiver.Hom.unop_inj (Arrow.w f.unop).symm))
  map_id _ := Arrow.hom_ext _ _ (by simp) (by simp)
  map_comp _ _ := Arrow.hom_ext _ _ (by simp) (by simp)

/-- The cokernel of the dual differential. -/
noncomputable abbrev transpose (F : Cᵒᵖ ⥤ D) : (Arrow C)ᵒᵖ ⥤ D :=
  dualArrow F ⋙ coker D

/-- Fix the degree-one component while setting the differential to zero. -/
private abbrev detached (A : Arrow C) := Arrow.mk (0 : A.left ⟶ A.right)

private def compareSquare (A : Arrow C) (u : A.left ⟶ A.left) : A ⟶ detached A :=
  Arrow.homMk u 0 (by simp [detached])

omit [HasCokernels C] in
set_option backward.isDefEq.respectTransparency false in
private theorem leg_eq_zero (F : Cᵒᵖ ⥤ D) [F.PreservesZeroMorphisms]
    (A : Arrow C) {Y : D} (leg : (transpose F).obj (op A) ⟶ Y)
    (h : (transpose F).map (compareSquare A (𝟙 _)).op ≫ leg =
         (transpose F).map (compareSquare A 0).op ≫ leg) : leg = 0 := by
  have h' := congrArg (fun k => cokernel.π (F.map (detached A).hom.op) ≫ k) h
  apply (cancel_epi (cokernel.π (F.map A.hom.op))).mp
  change cokernel.π (F.map (detached A).hom.op) ≫
      (cokernel.desc _ (F.map (compareSquare A (𝟙 _)).left.op ≫ cokernel.π _) _) ≫ leg =
    cokernel.π (F.map (detached A).hom.op) ≫
      (cokernel.desc _ (F.map (compareSquare A 0).left.op ≫ cokernel.π _) _) ≫ leg at h'
  rw [cokernel.π_desc_assoc, cokernel.π_desc_assoc] at h'
  simp [compareSquare] at h'
  rw [comp_zero]
  exact h'

/-- The colimit over each comma category is zero. No pre-existing Kan extension
or cocompleteness assumption is necessary. -/
noncomputable def zero_isPointwiseLeftKanExtension [HasZeroObject D]
    (F : Cᵒᵖ ⥤ D) [F.PreservesZeroMorphisms] :
    (Functor.LeftExtension.mk (0 : Cᵒᵖ ⥤ D)
      (0 : transpose F ⟶ (coker C).op ⋙ (0 : Cᵒᵖ ⥤ D))).IsPointwiseLeftKanExtension := by
  intro Y
  refine { desc := fun _ => 0, fac := ?_, uniq := ?_ }
  · intro s j
    rw [comp_zero]
    symm
    let A := j.left.unop
    let f := compareSquare A (𝟙 _)
    let g := compareSquare A 0
    let k : CostructuredArrow (coker C).op Y :=
      CostructuredArrow.mk ((coker C).op.map f.op ≫ j.hom)
    let i : k ⟶ j := CostructuredArrow.homMk f.op (by rfl)
    let i' : k ⟶ j := CostructuredArrow.homMk g.op (by rfl)
    exact leg_eq_zero F A (s.ι.app j) ((s.w i).trans (s.w i').symm)
  · intro s m _
    exact (Functor.zero_obj Y).eq_of_src _ _

/-- Hence the ordinary left Kan extension of the transpose is zero. -/
theorem zero_isLeftKanExtension [HasZeroObject D] (F : Cᵒᵖ ⥤ D)
    [F.PreservesZeroMorphisms] :
    (0 : Cᵒᵖ ⥤ D).IsLeftKanExtension
      (0 : transpose F ⟶ (coker C).op ⋙ (0 : Cᵒᵖ ⥤ D)) :=
  ⟨⟨(zero_isPointwiseLeftKanExtension F).isUniversal⟩⟩

end DerivedTranspose
