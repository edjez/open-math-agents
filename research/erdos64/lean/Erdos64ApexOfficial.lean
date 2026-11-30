import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1
import Erdos64ApexProjection

/-! Two finite degree defects suffice for the complete bounded bank branch of PR 44927. -/

namespace Erdos64ApexOfficial
open SimpleGraph
open OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1

theorem apex_H1_of_two_defects_21
    (finiteCase : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (M : Finset W),
      3 ≤ Fintype.card W → Fintype.card W ≤ 21 → M.card ≤ 2 →
      (∀ w, 2 ≤ H.degree w) → (∀ w ∉ M, 3 ≤ H.degree w) → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.H1 := by
  intro W _ K _ z size low _ _ _ bip _
  exact Erdos64ApexProjection.apex_dyadic_of_two_defects_21 K z
    (fun v => low.trans (K.minDegree_le_degree v)) size bip finiteCase

theorem bounded_bank_H2_of_two_defects_21
    (finiteCase : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (M : Finset W),
      3 ≤ Fintype.card W → Fintype.card W ≤ 21 → M.card ≤ 2 →
      (∀ w, 2 ≤ H.degree w) → (∀ w ∉ M, 3 ≤ H.degree w) → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1.H2 := by
  intro V G finite dec a b C D
  dsimp only
  intro floor block _ _ _ _ _ closed _ bip ux uy _ _ _ _ _ cap _ _ path
  obtain ⟨x, _, first⟩ := ux
  obtain ⟨y, _, last⟩ := uy
  obtain ⟨p, hp, len, inside, _⟩ := path
  obtain ⟨W, fi, K, dK, z, size, low, _, _, color, _, lift⟩ :=
    oddBankCore G block C first last bip closed (fun i _ => floor.trans (G.minDegree_le_degree i))
      p hp (by omega) (by rw [len]; decide) inside
  apply liftDyadicCycle lift
  exact Erdos64ApexProjection.apex_dyadic_of_two_defects_21 K z
    (fun v => low.trans (K.minDegree_le_degree v)) (by omega) color finiteCase

end Erdos64ApexOfficial
