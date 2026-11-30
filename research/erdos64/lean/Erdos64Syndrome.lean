import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

namespace Erdos64Syndrome

open Finset
open scoped symmDiff

variable {L R : Type*}

/-- The right vertices incident to an odd number of selected left vertices. -/
def syndrome [Fintype R] (a : L → R → Prop) [DecidableRel a] (S : Finset L) : Finset R :=
  univ.filter (fun r => Odd ((S.filter (fun l => a l r)).card))

private theorem filter_symmDiff [DecidableEq L] (p : L → Prop) [DecidablePred p] (S T : Finset L) :
    (S ∆ T).filter p = (S.filter p) ∆ (T.filter p) := by
  ext l
  simp only [mem_filter, mem_symmDiff]
  tauto

private theorem card_symmDiff_add_twice_inter [DecidableEq L] (S T : Finset L) :
    (S ∆ T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have h := Finset.card_union_add_card_inter S T
  have hd : (S ∆ T).card + (S ∩ T).card = (S ∪ T).card := by
    rw [symmDiff_eq_sup_sdiff_inf]
    exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left.trans Finset.subset_union_left)
  omega

/-- Symmetric difference on the left gives symmetric difference of the parity syndromes. -/
theorem syndrome_symmDiff [Fintype R] [DecidableEq L] [DecidableEq R]
    (a : L → R → Prop) [DecidableRel a] (S T : Finset L) :
    syndrome a (S ∆ T) = syndrome a S ∆ syndrome a T := by
  ext r
  have h := card_symmDiff_add_twice_inter (S.filter (fun l => a l r)) (T.filter (fun l => a l r))
  simp only [syndrome, mem_filter, mem_univ, true_and, mem_symmDiff, filter_symmDiff, Nat.odd_iff]
  omega

/-- For a finite balanced incidence relation of right degree three, some nonempty proper
selection of left vertices has at most one odd right neighborhood. -/
theorem exists_subset_odd_card_le_one {L R : Type*} [Fintype L] [Fintype R] [Nonempty R]
    (a : L → R → Prop) [DecidableRel a] (hcard : Fintype.card L = Fintype.card R)
    (hright : ∀ r, ((univ : Finset L).filter (fun l => a l r)).card = 3) :
    ∃ S : Finset L, S.Nonempty ∧ S ≠ univ ∧
      ((univ : Finset R).filter (fun r => Odd ((S.filter (fun l => a l r)).card))).card ≤ 1 := by
  classical
  have hzero : syndrome a ∅ = ∅ := by simp [syndrome]
  have hall : syndrome a univ = univ := by
    have hodd : Odd (3 : ℕ) := by decide
    simp [syndrome, hright, hodd]
  obtain ⟨r⟩ := ‹Nonempty R›
  have hsize : 3 ≤ Fintype.card R := by
    simpa only [hright, card_univ, hcard] using
      (Finset.card_filter_le (univ : Finset L) (fun l => a l r))
  by_cases hinj : Function.Injective (syndrome a)
  · have hcards : Fintype.card (Finset L) = Fintype.card (Finset R) := by
      simp only [Fintype.card_finset, hcard]
    have hsurj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcards⟩).2
    obtain ⟨S, hS⟩ := hsurj {r}
    have hScard : (syndrome a S).card = 1 := by simp [hS]
    refine ⟨S, Finset.nonempty_iff_ne_empty.mpr ?_, ?_, hScard.le⟩
    · intro hs
      rw [hs, hzero, card_empty] at hScard
      omega
    · intro hs
      rw [hs, hall, card_univ] at hScard
      omega
  · obtain ⟨S, T, he, hne⟩ := Function.not_injective_iff.mp hinj
    have hST : syndrome a (S ∆ T) = ∅ := by
      rw [syndrome_symmDiff, he, Finset.symmDiff_eq_empty]
    have hSTcard : (syndrome a (S ∆ T)).card = 0 := by simp [hST]
    refine ⟨S ∆ T, Finset.symmDiff_nonempty.mpr hne, ?_, hSTcard.le.trans (by decide)⟩
    intro hs
    rw [hs, hall, card_univ] at hSTcard
    omega

end Erdos64Syndrome
