import Erdos64Majority
import Erdos64Parity
import Erdos64Polynomial

namespace Erdos64StrictCut

open Finset SimpleGraph

universe u v w

open Classical in
/-- Choose just one more right vertex than the number of left vertices. In a square-free graph,
the selected pairs give a graph of minimum degree at least three whose cycles double in the input. -/
theorem exists_small_contraction {V : Type w} {L : Type u} {R : Type v} [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (strict : Fintype.card L < Fintype.card R) (triples : R → Fin 3 ↪ L)
    (adjacent : ∀ r i, G.Adj (front (triples r i)) (back r)) (no4 : ¬ cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧ 3 ≤ H.minDegree ∧
      Fintype.card W ≤ 2 * (Fintype.card L + 1) / 3 ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  have cap : Fintype.card L + 1 ≤ (univ : Finset R).card := by simpa using Nat.succ_le_of_lt strict
  obtain ⟨U, _, hcard⟩ := Finset.exists_subset_card_eq cap
  let R₀ := ↥U
  have hR : Fintype.card R₀ = Fintype.card L + 1 := (Fintype.card_coe U).trans hcard
  let triples₀ (r : R₀) : Fin 3 ↪ L := triples r.val
  obtain ⟨pairs, nonempty, allowed, two, chosenDegree⟩ :=
    Erdos64Polynomial.exists_even_pairs triples₀ (by omega)
  let rel (l : L) (r : R₀) := G.Adj (front l) (back r.val)
  let f : L ⊕ R₀ → V := Sum.elim front (fun r => back r.val)
  have injective : Function.Injective f := by
    rintro (l | r) (l' | r') h
    · exact congrArg Sum.inl (front.injective h)
    · exact (apart l r'.val h).elim
    · exact (apart l' r.val h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (back.injective h))
  let hom : Erdos64Parity.incidenceGraph rel →g G := ⟨f, by
    rintro (l | r) (l' | r') h
    · exact h.elim
    · exact h
    · exact (show rel l' r from h).symm
    · exact h.elim⟩
  have contained : Erdos64Parity.incidenceGraph rel ⊑ G := ⟨hom.toCopy injective⟩
  have no4' : ¬cycleGraph 4 ⊑ Erdos64Parity.incidenceGraph rel := fun h => no4 (h.trans contained)
  let d (l : L) := (univ.filter (fun r => l ∈ pairs r)).card
  let S : Finset L := univ.filter (fun l => 0 < d l)
  have memS {l : L} {r : R₀} (hl : l ∈ pairs r) : l ∈ S :=
    mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hl⟩⟩⟩
  have included (r : R₀) : pairs r ⊆ S.filter (fun l => rel l r) := by
    intro l hl
    obtain ⟨i, _, h⟩ := mem_image.mp (allowed r hl)
    exact mem_filter.mpr ⟨memS hl, h ▸ adjacent r.val i⟩
  obtain ⟨Q, count, lift⟩ := Erdos64Parity.contract_pairs rel no4' S pairs included two
  have ne : Nonempty S := by
    obtain ⟨r, l, hl⟩ := nonempty
    exact ⟨⟨l, memS hl⟩⟩
  let := ne
  have degree (l : S) : 3 ≤ Q.degree l := by
    have positive : 0 < d l.val := (mem_filter.mp l.prop).2
    have h := chosenDegree l.val
    change d l.val = 0 ∨ 3 ≤ d l.val at h
    rw [count]
    change 3 ≤ d l.val
    omega
  have total : (∑ l : S, Q.degree l) ≤ 2 * Fintype.card R₀ := by
    have hfilter (r : R₀) : S.filter (fun l => l ∈ pairs r) = pairs r := by
      ext l
      exact mem_filter.trans ⟨And.right, fun h => ⟨memS h, h⟩⟩
    calc
      _ = ∑ l : S, d l.val := sum_congr rfl (fun l _ => count l)
      _ = ∑ l ∈ S, d l := by rw [← sum_attach S]; rfl
      _ = ∑ r : R₀, (pairs r).card := by
        simpa only [d, bipartiteAbove, bipartiteBelow, hfilter] using
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun l r => l ∈ pairs r) (s := S) (t := univ)
      _ ≤ ∑ _r : R₀, 2 := by
        apply sum_le_sum
        intro r _
        by_cases h : (pairs r).Nonempty
        · exact (two r h).le
        · simp [Finset.not_nonempty_iff_eq_empty.mp h]
      _ = _ := by simp [Nat.mul_comm]
  have lower : 3 * Fintype.card S ≤ ∑ l : S, Q.degree l := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := (univ : Finset S)) (fun l _ => degree l) :
      (∑ _l : S, 3) ≤ ∑ l : S, Q.degree l)
  exact ⟨S, inferInstance, Q, ne, Q.le_minDegree_of_forall_le_degree 3 degree, by omega,
    fun m hm h => (lift m hm h).trans contained⟩

open Classical in
/-- A minimum-degree-three oracle up to a finite order proves the unequal-side case
whenever the bound from the smaller side fits inside the oracle's range. -/
theorem cycle_of_small_side {V : Type w} {L : Type u} {R : Type v} [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (strict : Fintype.card L < Fintype.card R) (triples : R → Fin 3 ↪ L)
    (adjacent : ∀ r i, G.Adj (front (triples r i)) (back r)) {limit : ℕ}
    (side : 2 * (Fintype.card L + 1) / 3 ≤ limit)
    (small : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W ≤ limit → 3 ≤ H.minDegree → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_cases h4 : cycleGraph 4 ⊑ G
  · exact ⟨2, le_rfl, h4⟩
  obtain ⟨W, inst, H, ne, minimum, size, lift⟩ :=
    exists_small_contraction G front back apart strict triples adjacent h4
  let := inst
  let := ne
  obtain ⟨k, hk, witness⟩ := small W H (size.trans side) minimum
  have h3 : 3 ≤ 2^k := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)
  refine ⟨k+1, by omega, ?_⟩
  rw [pow_succ, Nat.mul_comm (2^k) 2]
  exact lift (2^k) h3 witness

open Classical in
/-- Verification through order 40 for minimum-degree-three graphs yields the case of a proper
bipartition of unequal sizes with the smaller side of size at most 60. -/
theorem bipartite_unequal_through_side_60_of_through_40 {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (color : G.Coloring Bool) (rightColor : Bool)
    (minimum : 3 ≤ G.minDegree)
    (strict : Fintype.card {v : V // color v ≠ rightColor} < Fintype.card {v : V // color v = rightColor})
    (side : Fintype.card {v : V // color v ≠ rightColor} ≤ 60)
    (small : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W ≤ 40 → 3 ≤ H.minDegree → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  let A : Set V := {v : V | color v = rightColor}
  let L := {v : V // v ∉ A}
  let front : L ↪ V := Function.Embedding.subtype _
  let back : A ↪ V := Function.Embedding.subtype _
  have hapart (l : L) (r : A) : front l ≠ back r := by
    intro h
    change l.val = r.val at h
    exact l.prop (h ▸ r.prop)
  have shapes (r : A) := Erdos64Majority.triple_across_cut G A r
    (minimum.trans (G.minDegree_le_degree r.val)) (by
      intro v h hv
      exact color.valid h (r.prop.trans hv.symm))
  choose triples adjacent using shapes
  have eₗ : Fintype.card L = Fintype.card {v : V // color v ≠ rightColor} := Fintype.card_congr (Equiv.refl _)
  have eᵣ : Fintype.card A = Fintype.card {v : V // color v = rightColor} := Fintype.card_congr (Equiv.refl _)
  have strict' : Fintype.card L < Fintype.card A := by rw [eₗ, eᵣ]; exact strict
  exact cycle_of_small_side G front back hapart strict' triples adjacent (by omega) small

end Erdos64StrictCut
