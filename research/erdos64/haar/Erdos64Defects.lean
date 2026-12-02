import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Counting failures of local commutation in three-matching graphs. -/
namespace Erdos64Defects

/-- If finite permutations send every point to a defect under at least one
choice, the number of choices times the number of defects covers the domain. -/
theorem card_le_perm_cover {I K : Type*} [Fintype I] [Fintype K]
    (σ : K → Equiv.Perm I) (bad : I → Prop) [DecidablePred bad]
    (cover : ∀ i, ∃ k, bad (σ k i)) :
    Fintype.card I ≤ Fintype.card K * Fintype.card {i // bad i} := by
  classical
  choose k hk using cover
  let pick (i : I) : K × {j // bad j} := (k i, ⟨σ (k i) i,hk i⟩)
  have injective : Function.Injective pick := by
    intro i j eq
    have same : k i = k j := congrArg Prod.fst eq
    have image : σ (k i) i = σ (k j) j := congrArg (fun p => p.2.val) eq
    rw [←same] at image
    exact (σ (k i)).injective image
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective pick injective

/-- A single L-shaped patch uses the four commuting squares based at these points. -/
def commutesAt {I : Type*} (U V : I → I) (i : I) := U (V i) = V (U i)

open Classical in
theorem four_sites {I : Type*} [Fintype I] (U V : Equiv.Perm I)
    (noPatch : ∀ x, ¬(commutesAt U V x ∧ commutesAt U V (V x) ∧
      commutesAt U V (V (V x)) ∧ commutesAt U V (U x))) :
    Fintype.card I ≤ 4 * Fintype.card {i // ¬commutesAt U V i} := by
  classical
  let perms : Fin 4 → Equiv.Perm I := ![Equiv.refl I,V,V.trans V,U]
  apply (show Fintype.card (Fin 4) = 4 by decide) ▸
    card_le_perm_cover perms (fun i => ¬commutesAt U V i) _
  intro x
  by_contra! none
  exact noPatch x ⟨none (0:Fin 4),none (1:Fin 4),none (2:Fin 4),none (3:Fin 4)⟩

end Erdos64Defects
