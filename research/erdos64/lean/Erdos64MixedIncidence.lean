import Mathlib
import Erdos64Syndrome
import Erdos64Parity
import Erdos64Double

/-!
# A mixed-degree bipartite descent for Erdős Problem 64

Select three edges at each left vertex. If the right class has one extra
vertex, the parity map either has a nonzero kernel or hits a singleton.
The latter follows from the elementary structure of a codimension-one
image and the odd neighborhood of each selected left vertex.
-/

namespace Erdos64MixedIncidence

open Finset SimpleGraph Erdos64Syndrome Erdos64Parity
open scoped symmDiff Classical

universe u v

/-- A rectangular incidence relation with one extra row and triples as
columns has a nonempty left set with at most one odd right neighborhood. -/
theorem exists_nearly_even {L : Type u} {R : Type v} [Fintype L] [Fintype R] [Nonempty L]
    (a : L → R → Prop) [DecidableRel a] (size : Fintype.card R = Fintype.card L + 1)
    (left : ∀ l, (univ.filter (a l)).card = 3) :
    ∃ S : Finset L, S.Nonempty ∧ (syndrome a S).card ≤ 1 := by
  classical
  have zero : syndrome a ∅ = ∅ := by simp [syndrome]
  by_cases hinj : Function.Injective (syndrome a)
  · by_contra no
    have noSingle (S : Finset L) (r : R) : syndrome a S ≠ {r} := by
      intro hs
      have ne : S.Nonempty := by
        apply nonempty_iff_ne_empty.mpr
        intro h
        rw [h, zero] at hs
        simp at hs
      exact no ⟨S, ne, by simp [hs]⟩
    obtain ⟨l⟩ := ‹Nonempty L›
    obtain ⟨r, s, t, h₁, h₂, h₃, eqThree⟩ := card_eq_three.mp (left l)
    have singleton : syndrome a {l} = ({r, s, t} : Finset R) := by
      rw [← eqThree]
      ext z
      have hset : ({l} : Finset L).filter (fun x => a x z) =
          if a l z then {l} else ∅ := by
        ext y
        by_cases hy : y = l
        · subst y
          by_cases hz : a l z <;> simp [hz]
        · by_cases hz : a l z <;> simp [hy, hz]
      simp only [syndrome, mem_filter, mem_univ, true_and, hset]
      by_cases hz : a l z <;> simp [hz]
    let toggle : Bool × Finset L → Finset R :=
      fun x => if x.1 then syndrome a x.2 ∆ {r} else syndrome a x.2
    have separated (S T : Finset L) : syndrome a S ∆ {r} ≠ syndrome a T := by
      intro h
      apply noSingle (S ∆ T) r
      rw [syndrome_symmDiff]
      simpa only [symmDiff_symmDiff_cancel_left] using
        (congrArg (fun U => syndrome a S ∆ U) h).symm
    have injective : Function.Injective toggle := by
      rintro ⟨b, S⟩ ⟨c, T⟩ h
      cases b <;> cases c <;> simp only [toggle, Bool.false_eq_true, ↓reduceIte] at h
      · exact congrArg (fun U => (false, U)) (hinj h)
      · exact (separated T S h.symm).elim
      · exact (separated S T h).elim
      · exact congrArg (fun U => (true, U)) (hinj (symmDiff_left_injective _ h))
    have cardEq : Fintype.card (Bool × Finset L) = Fintype.card (Finset R) := by
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_finset, Fintype.card_finset,
        size, pow_succ, Nat.mul_comm]
    have surj := ((Fintype.bijective_iff_injective_and_card toggle).mpr ⟨injective, cardEq⟩).2
    obtain ⟨⟨b, T⟩, hT⟩ := surj {s}
    cases b
    · exact noSingle T s (by simpa [toggle] using hT)
    · have pair : syndrome a T = ({r, s} : Finset R) := by
        have h : syndrome a T ∆ {r} = {s} := by simpa [toggle] using hT
        have eq : syndrome a T = ({s} : Finset R) ∆ {r} := by
          simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ {r}) h
        rw [eq]
        ext x
        simp only [mem_symmDiff, mem_singleton, mem_insert]
        grind
      apply noSingle ({l} ∆ T) t
      rw [syndrome_symmDiff, singleton, pair, symmDiff_comm, symmDiff_of_le]
      · ext x
        simp only [mem_sdiff, mem_insert, mem_singleton]
        grind
      · intro x hx
        grind
  · obtain ⟨S, T, h, distinct⟩ := Function.not_injective_iff.mp hinj
    refine ⟨S ∆ T, Finset.symmDiff_nonempty.mpr distinct, ?_⟩
    simp [syndrome_symmDiff, h]

/-- A rectangular relation with selected triples and right degrees at most
three yields a smaller cubic counterexample if the original graph has no
dyadic cycle. Only edges in the original graph are used for cycle lifting. -/
theorem cubic_of_small_syndrome {L : Type u} {R : Type v} [Fintype L] [Fintype R] [Nonempty L]
    (rel chosen : L → R → Prop) [DecidableRel rel] [DecidableRel chosen]
    (within : ∀ l r, chosen l r → rel l r)
    (smallSyndrome : ∃ S : Finset L, S.Nonempty ∧ (syndrome chosen S).card ≤ 1)
    (left : ∀ l, (univ.filter (chosen l)).card = 3)
    (right : ∀ r, (univ.filter (fun l => chosen l r)).card ≤ 3)
    (bad : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ incidenceGraph rel) :
    ∃ (W : Type u) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      Nonempty W ∧ Fintype.card W ≤ 2 * Fintype.card L ∧
      (∀ x, Q.degree x = 3) ∧ (∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ Q) := by
  classical
  obtain ⟨S, someS, atMost⟩ := smallSyndrome
  let hits (r : R) := S.filter (fun l => chosen l r)
  have bound (r : R) : (hits r).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ (subset_univ S))).trans (right r)
  have included (r : R) : hits r ⊆ S.filter (fun l => rel l r) := by
    intro l hl
    exact mem_filter.mpr ⟨(mem_filter.mp hl).1, within l r (mem_filter.mp hl).2⟩
  have no4 : ¬ cycleGraph 4 ⊑ incidenceGraph rel := bad 2 (by decide)
  have cardS : Fintype.card S ≤ Fintype.card L :=
    Fintype.card_le_of_injective (fun s : S => s.val) Subtype.val_injective
  have noDyadic {W : Type u} (Q : SimpleGraph W)
      (lift : ∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2 * m) ⊑ incidenceGraph rel)
      (k : ℕ) (hk : 2 ≤ k) (hcycle : cycleGraph (2 ^ k) ⊑ Q) : False := by
    have hm : 3 ≤ 2 ^ k := (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
    apply bad (k + 1) (by omega)
    rw [pow_succ, Nat.mul_comm]
    exact lift _ hm hcycle
  by_cases noOdd : syndrome chosen S = ∅
  · have even (r : R) : Even (hits r).card := by
      apply Nat.not_odd_iff_even.mp
      intro odd
      have member : r ∈ syndrome chosen S := mem_filter.mpr ⟨mem_univ _, odd⟩
      rw [noOdd] at member
      exact notMem_empty _ member
    obtain ⟨Q, count, lift⟩ := contract_pairs rel no4 S hits included
      (fun r h => card_two_of_even _ h (bound r) (even r))
    have degree (x : S) : Q.degree x = 3 := by
      rw [count, ← left x.val]
      congr 1
      ext r
      simp [hits, x.property]
    refine ⟨S, inferInstance, Q, fun _ _ => Classical.propDecidable _, ?_, ?_, degree, noDyadic Q lift⟩
    · exact ⟨⟨someS.choose, someS.choose_spec⟩⟩
    · omega
  · obtain ⟨r₀, hr₀⟩ := nonempty_iff_ne_empty.mpr noOdd
    have odd : Odd (hits r₀).card := (mem_filter.mp hr₀).2
    have even (r : R) (hr : r ≠ r₀) : Even (hits r).card := by
      apply Nat.not_odd_iff_even.mp
      intro h
      have member : r ∈ syndrome chosen S := mem_filter.mpr ⟨mem_univ _, h⟩
      exact hr ((Finset.card_le_one.mp atMost) r member r₀ hr₀)
    have oddSize : 0 < (hits r₀).card ∧ ((hits r₀).card = 1 ∨ (hits r₀).card = 3) := by
      obtain ⟨k, hk⟩ := odd
      have h := bound r₀
      omega
    obtain ⟨w, hw⟩ := card_pos.mp oddSize.1
    let z : S := ⟨w, (mem_filter.mp hw).1⟩
    let pairs (r : R) := if r = r₀ then (hits r).erase w else hits r
    have pairsSubset (r : R) : pairs r ⊆ hits r := by
      by_cases h : r = r₀
      · simpa only [pairs, if_pos h] using (erase_subset w (hits r))
      · simp [pairs, h]
    have pairSize (r : R) (hn : (pairs r).Nonempty) : (pairs r).card = 2 := by
      by_cases h : r = r₀
      · subst r
        have hp := card_pos.mpr hn
        simp only [pairs, if_pos rfl, card_erase_of_mem hw] at hp ⊢
        have h := oddSize.2
        omega
      · have ne : (hits r).Nonempty := by simpa only [pairs, if_neg h] using hn
        simpa only [pairs, if_neg h] using card_two_of_even _ ne (bound r) (even r h)
    obtain ⟨Q, count, lift⟩ := contract_pairs rel no4 S pairs
      (fun r => (pairsSubset r).trans (included r)) pairSize
    have pair_mem (x : S) (r : R) :
        x.val ∈ pairs r ↔ chosen x.val r ∧ (r ≠ r₀ ∨ x.val ≠ w) := by
      by_cases h : r = r₀ <;> simp [pairs, hits, h, x.property, and_comm]
    have countedRoot : univ.filter (fun r => z.val ∈ pairs r) =
        (univ.filter (chosen w)).erase r₀ := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_erase, pair_mem]
      simp [z, and_comm]
    have rootDegree : Q.degree z = 2 := by
      rw [count, countedRoot, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩),
        left]
    have other (x : S) (hx : x ≠ z) : Q.degree x = 3 := by
      have ne : x.val ≠ w := fun h => hx (Subtype.ext h)
      have counted : univ.filter (fun r => x.val ∈ pairs r) = univ.filter (chosen x.val) := by
        ext r
        simp [pair_mem, ne]
      rw [count, counted, left]
    obtain ⟨H, degree, carry⟩ := Erdos64Double.complete_defect Q z rootDegree other
    refine ⟨S ⊕ S, inferInstance, H, fun _ _ => Classical.propDecidable _, ⟨Sum.inl z⟩, ?_,
      degree, noDyadic H (fun m hm c => lift m hm (carry m hm c))⟩
    rw [Fintype.card_sum]
    omega

/-- A rectangular relation with selected triples and right degrees at most
three yields a smaller cubic counterexample if the original graph has no
dyadic cycle. Only edges in the original graph are used for cycle lifting. -/
theorem smaller_cubic_of_triples {L : Type u} {R : Type v} [Fintype L] [Fintype R] [Nonempty L]
    (rel chosen : L → R → Prop) [DecidableRel rel] [DecidableRel chosen]
    (within : ∀ l r, chosen l r → rel l r)
    (size : Fintype.card R = Fintype.card L + 1)
    (left : ∀ l, (univ.filter (chosen l)).card = 3)
    (right : ∀ r, (univ.filter (fun l => chosen l r)).card ≤ 3)
    (bad : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ incidenceGraph rel) :
    ∃ (W : Type u) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      Nonempty W ∧ Fintype.card W < Fintype.card (L ⊕ R) ∧
      (∀ x, Q.degree x = 3) ∧ (∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ Q) := by
  classical
  obtain ⟨W, fw, Q, dq, ne, bound, degree, badQ⟩ := cubic_of_small_syndrome
    rel chosen within (exists_nearly_even chosen size left) left right bad
  refine ⟨W, fw, Q, dq, ne, ?_, degree, badQ⟩
  rw [Fintype.card_sum, size]
  omega

/-- If the right side is cubic and has one more vertex than the left side,
minimum degree three on the left suffices for descent to a smaller cubic graph. -/
theorem smaller_cubic_of_three_surplus {L : Type u} {R : Type v} [Fintype L] [Fintype R]
    (rel : L → R → Prop) [DecidableRel rel] (size : Fintype.card R = Fintype.card L + 1)
    (left : ∀ l, 3 ≤ (univ.filter (rel l)).card)
    (right : ∀ r, (univ.filter (fun l => rel l r)).card = 3)
    (bad : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ incidenceGraph rel) :
    ∃ (W : Type u) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      Nonempty W ∧ Fintype.card W < Fintype.card (L ⊕ R) ∧
      (∀ x, Q.degree x = 3) ∧ (∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ Q) := by
  classical
  have : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r⟩ := ‹Nonempty R›
  obtain ⟨l, _⟩ := card_pos.mp (show 0 < (univ.filter (fun l => rel l r)).card by rw [right]; decide)
  have : Nonempty L := ⟨l⟩
  have choices (u : L) : ∃ T ⊆ univ.filter (rel u), (T : Finset R).card = 3 :=
    exists_subset_card_eq (left u)
  choose T members degree using choices
  let chosen (u : L) (v : R) : Prop := v ∈ T u
  have within (u : L) (v : R) (h : chosen u v) : rel u v := (mem_filter.mp (members u h)).2
  have leftChosen (u : L) : (univ.filter (chosen u)).card = 3 := by
    have eq : univ.filter (chosen u) = T u := by ext v; simp [chosen]
    rw [eq, degree]
  have rightChosen (v : R) : (univ.filter (fun u => chosen u v)).card ≤ 3 := by
    rw [← right v]
    exact card_le_card (fun u h => mem_filter.mpr ⟨mem_univ _, within u v (mem_filter.mp h).2⟩)
  exact smaller_cubic_of_triples rel chosen within size leftChosen rightChosen bad

/-- A total excess of three above the left degree floor is equivalent to
one extra right vertex when every right vertex has degree three. -/
theorem smaller_cubic_of_total_excess_three {L : Type u} {R : Type v} [Fintype L] [Fintype R]
    (rel : L → R → Prop) [DecidableRel rel]
    (left : ∀ l, 3 ≤ (univ.filter (rel l)).card)
    (right : ∀ r, (univ.filter (fun l => rel l r)).card = 3)
    (excess : (∑ l : L, ((univ.filter (rel l)).card - 3)) = 3)
    (bad : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ incidenceGraph rel) :
    ∃ (W : Type u) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      Nonempty W ∧ Fintype.card W < Fintype.card (L ⊕ R) ∧
      (∀ x, Q.degree x = 3) ∧ (∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ Q) := by
  have edgeCount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    (s := (univ : Finset L)) (t := (univ : Finset R))
  have count : (∑ l : L, (univ.filter (rel l)).card) = 3 * Fintype.card R := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, right, Nat.mul_comm] using edgeCount
  have countLeft : (∑ l : L, (univ.filter (rel l)).card) = 3 * Fintype.card L + 3 := by
    calc
      _ = ∑ l : L, (3 + ((univ.filter (rel l)).card - 3)) := by
        apply sum_congr rfl
        intro l _
        have h := left l
        omega
      _ = _ := by rw [sum_add_distrib, excess]; simp [Nat.mul_comm]
  have size : Fintype.card R = Fintype.card L + 1 := by omega
  exact smaller_cubic_of_three_surplus rel size left right bad

end Erdos64MixedIncidence
