import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1
import Erdos64BankProjection

/-! The bounded bipartite bank on at most 65 vertices reduces to the one-defect census. -/

namespace Erdos64BankOfficial
open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos64_erdos_64_R3_H1_R2 (trimTerminalPath)

theorem bounded_bank_H2_of_near21
    (near21 : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W ≤ 21 → 2 ≤ H.degree z → (∀ w ≠ z, 3 ≤ H.degree w) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1.H2 := by
  classical
  intro V G finite dec a b C D
  dsimp only
  intro floor _ _ _ _ _ _ closed _ bip ux uy _ _ _ _ _ cap _ _ path
  obtain ⟨x, _, first⟩ := ux
  obtain ⟨y, _, last⟩ := uy
  obtain ⟨p, hp, len, inside, _⟩ := path
  obtain ⟨r, _, lr⟩ := trimTerminalPath C first last p hp (by omega) inside
  let c := (G.induce C).recolorOfEquiv finTwoEquiv bip.some
  have opposite : c x ≠ c y := by
    intro eq
    have even := (c.even_length_iff_congr r).mpr (Bool.eq_iff_iff.mp eq)
    exact (by decide : ¬ Even (19 : ℕ)) (len ▸ lr ▸ even.add even_two)
  have xy : x ≠ y := fun e => opposite (congrArg c e)
  have loss (v : C) (T : Finset V) (cover : ∀ w, G.Adj v.val w → w ∉ C → w ∈ T) :
      G.degree v.val ≤ (G.induce C).degree v + T.card := by
    have keep := congrArg Finset.card (G.map_neighborFinset_induce v)
    rw [card_map,card_neighborFinset_eq_degree] at keep
    have sub : G.neighborFinset v.val ⊆ (G.neighborFinset v.val ∩ C.toFinset) ∪ T := by
      intro w hw
      by_cases hc : w ∈ C
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, Set.mem_toFinset.mpr hc⟩)
      · exact mem_union_right _ (cover w ((G.mem_neighborFinset ..).mp hw) hc)
    have bound := (card_le_card sub).trans (card_union_le ..)
    simpa only [card_neighborFinset_eq_degree, ←keep] using bound
  have exterior {v : C} {w : V} (edge : G.Adj v.val w) (out : w ∉ C) :
      (v = x ∧ w = a) ∨ (v = y ∧ w = b) := by
    rcases closed v.val v.prop w edge with h | h | h
    · exact (out h).elim
    · exact Or.inl ⟨first v (h ▸ edge.symm),h⟩
    · exact Or.inr ⟨last v (h ▸ edge.symm),h⟩
  have dx : 2 ≤ (G.induce C).degree x := by
    have l := loss x {a} (fun _ e h => mem_singleton.mpr (((exterior e h).resolve_right (fun p => xy p.1)).2))
    have := floor.trans (G.minDegree_le_degree x.val)
    simp only [card_singleton] at l
    omega
  have dy : 2 ≤ (G.induce C).degree y := by
    have l := loss y {b} (fun _ e h => mem_singleton.mpr (((exterior e h).resolve_left (fun p => xy p.1.symm)).2))
    have := floor.trans (G.minDegree_le_degree y.val)
    simp only [card_singleton] at l
    omega
  have ordinary (v : C) (nx : v ≠ x) (ny : v ≠ y) : 3 ≤ (G.induce C).degree v := by
    have l := loss v ∅ (fun _ e h => ((exterior e h).elim (fun p => nx p.1) (fun p => ny p.1)).elim)
    simpa only [card_empty, Nat.add_zero] using (floor.trans (G.minDegree_le_degree v.val)).trans l
  have size : Fintype.card C ≤ 65 := by
    rw [Set.fintypeCard_eq_ncard]
    omega
  have solved : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G.induce C := by
    by_cases four : cycleGraph 4 ⊑ G.induce C
    · exact ⟨2, le_rfl, four⟩
    obtain ⟨W, fi, H, z, hW, low, reg, lift⟩ :=
      Erdos64BankProjection.opposite_marks_projection_65 (G.induce C) x y c size dx dy ordinary opposite four
    obtain ⟨k,hk,h⟩ := near21 W H z hW low reg
    refine ⟨k+1,by omega,?_⟩
    rw [pow_succ, Nat.mul_comm]
    exact lift _ ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)) h
  obtain ⟨k, hk, h⟩ := solved
  have ambient := h.trans (Embedding.induce (G := G) C).isContained
  obtain ⟨v, q, hq, len⟩ := (cycleGraph_isContained_iff
    ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk))).mp ambient
  exact ⟨k,v,q,hk,hq,len⟩

end Erdos64BankOfficial
