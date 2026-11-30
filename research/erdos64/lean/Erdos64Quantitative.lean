import Erdos64Bipartition
import Erdos64Double
import Erdos64Syndrome

namespace Erdos64Quantitative

open Finset SimpleGraph

variable {L R : Type*}

private theorem sum_selected_incidence [Fintype R] (a : L → R → Prop) [DecidableRel a]
    (left : ∀ l, ((univ : Finset R).filter (a l)).card = 3) (S : Finset L) :
    (∑ r : R, (S.filter (fun l => a l r)).card) = 3 * S.card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow a (s := S) (t := univ)
  simpa [bipartiteAbove, bipartiteBelow, left, Nat.mul_comm] using h.symm

private theorem sum_odd_indicators [Fintype R] (a : L → R → Prop) [DecidableRel a] (S : Finset L) :
    (∑ r : R, if Odd (S.filter (fun l => a l r)).card then 1 else 0) =
      (Erdos64Syndrome.syndrome a S).card := by
  rw [Erdos64Syndrome.syndrome, card_eq_sum_ones, sum_filter]

private theorem selected_incidence_le [Fintype L] (a : L → R → Prop) [DecidableRel a]
    (right : ∀ r, ((univ : Finset L).filter (fun l => a l r)).card = 3) (S : Finset L) (r : R) :
    (S.filter (fun l => a l r)).card ≤ 2 + if Odd (S.filter (fun l => a l r)).card then 1 else 0 := by
  have h3 := (card_le_card (filter_subset_filter (fun l => a l r) (subset_univ S))).trans (right r).le
  split_ifs with h
  · omega
  · rw [Nat.odd_iff] at h
    omega

/-- A selected right neighborhood contributes at most two incidences, plus one if it is odd. -/
theorem selected_card_bound [Fintype L] [Fintype R] (a : L → R → Prop) [DecidableRel a]
    (left : ∀ l, ((univ : Finset R).filter (a l)).card = 3)
    (right : ∀ r, ((univ : Finset L).filter (fun l => a l r)).card = 3) (S : Finset L) :
    3 * S.card ≤ 2 * Fintype.card R + (Erdos64Syndrome.syndrome a S).card := by
  rw [← sum_selected_incidence a left S, ← sum_odd_indicators a S]
  calc
    _ ≤ ∑ r : R, (2 + if Odd (S.filter (fun l => a l r)).card then 1 else 0) :=
      sum_le_sum (fun r _ => selected_incidence_le a right S r)
    _ = _ := by rw [sum_add_distrib]; simp [Nat.mul_comm]

/-- Selecting at most one odd right neighborhood bounds the order after doubling. -/
theorem doubled_selected_card_bound [Fintype L] [Fintype R] (a : L → R → Prop) [DecidableRel a]
    (left : ∀ l, ((univ : Finset R).filter (a l)).card = 3)
    (right : ∀ r, ((univ : Finset L).filter (fun l => a l r)).card = 3) (S : Finset L)
    (hodd : (Erdos64Syndrome.syndrome a S).card ≤ 1) :
    2 * S.card ≤ 2 * ((2 * Fintype.card R + 1) / 3) := by
  have h := selected_card_bound a left right S
  omega

/-- The selected set and its incidence syndrome have the same cardinality parity. -/
theorem selected_card_parity [Fintype R] (a : L → R → Prop) [DecidableRel a]
    (left : ∀ l, ((univ : Finset R).filter (a l)).card = 3) (S : Finset L) :
    S.card % 2 = (Erdos64Syndrome.syndrome a S).card % 2 := by
  have h := congrArg (· % 2) (sum_selected_incidence a left S)
  rw [sum_nat_mod] at h
  have hpoint (r : R) : (S.filter (fun l => a l r)).card % 2 =
      if Odd (S.filter (fun l => a l r)).card then 1 else 0 := by
    split_ifs with hh
    · exact Nat.odd_iff.mp hh
    · exact Nat.not_odd_iff.mp hh
  simp_rw [hpoint, sum_odd_indicators a S] at h
  omega

/-- Equality in the incidence bound forces equality at each right vertex. -/
theorem saturated_selected_incidence [Fintype L] [Fintype R] (a : L → R → Prop) [DecidableRel a]
    (left : ∀ l, ((univ : Finset R).filter (a l)).card = 3)
    (right : ∀ r, ((univ : Finset L).filter (fun l => a l r)).card = 3) (S : Finset L)
    (h : 3 * S.card = 2 * Fintype.card R + (Erdos64Syndrome.syndrome a S).card) (r : R) :
    (S.filter (fun l => a l r)).card = 2 + if Odd (S.filter (fun l => a l r)).card then 1 else 0 := by
  by_contra hn
  have hlt := lt_of_le_of_ne (selected_incidence_le a right S r) hn
  have hsum := sum_lt_sum (fun t _ => selected_incidence_le a right S t) ⟨r, mem_univ r, hlt⟩
  rw [sum_selected_incidence a left S, sum_add_distrib, sum_odd_indicators a S] at hsum
  simp [h, Nat.mul_comm] at hsum

/-- At equality with a singleton syndrome, the unselected left vertices cover each right
vertex exactly once apart from the exceptional right vertex, which they omit. -/
theorem saturated_complement [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (a : L → R → Prop) [DecidableRel a] (left : ∀ l, ((univ : Finset R).filter (a l)).card = 3)
    (right : ∀ r, ((univ : Finset L).filter (fun l => a l r)).card = 3) (S : Finset L)
    {r₀ : R} (hS : Erdos64Syndrome.syndrome a S = {r₀})
    (equality : 3 * S.card = 2 * Fintype.card R + (Erdos64Syndrome.syndrome a S).card) (r : R) :
    (((univ : Finset L) \ S).filter (fun l => a l r)).card = if r = r₀ then 0 else 1 := by
  have hlocal := saturated_selected_incidence a left right S equality r
  have hmem : Odd (S.filter (fun l => a l r)).card ↔ r = r₀ := by
    have hm : r ∈ Erdos64Syndrome.syndrome a S ↔ Odd (S.filter (fun l => a l r)).card := by
      simp [Erdos64Syndrome.syndrome]
    rw [hS, mem_singleton] at hm
    exact hm.symm
  have hfilter : ((univ : Finset L) \ S).filter (fun l => a l r) =
      (univ.filter fun l => a l r) \ (S.filter fun l => a l r) := by
    ext l
    simp only [mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  rw [hfilter, card_sdiff_of_subset (filter_subset_filter _ (subset_univ S)), right]
  by_cases hr : r = r₀
  · simp only [if_pos hr, if_pos (hmem.mpr hr)] at hlocal ⊢
    omega
  · simp only [if_neg hr, if_neg (mt hmem.mp hr)] at hlocal ⊢
    omega

/-- The only selection exceeding doubled order 48 at input order 74 has size 25
and its complement has the exact cover property. -/
theorem order_74_tight_case [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (a : L → R → Prop) [DecidableRel a] (left : ∀ l, ((univ : Finset R).filter (a l)).card = 3)
    (right : ∀ r, ((univ : Finset L).filter (fun l => a l r)).card = 3) (S : Finset L)
    (h37 : Fintype.card R = 37) (hodd : (Erdos64Syndrome.syndrome a S).card ≤ 1)
    (hbig : 48 < 2 * S.card) : S.card = 25 ∧ ∃ r₀ : R,
      Erdos64Syndrome.syndrome a S = {r₀} ∧ ∀ r : R,
      (((univ : Finset L) \ S).filter (fun l => a l r)).card = if r = r₀ then 0 else 1 := by
  have h := selected_card_bound a left right S
  have hS : S.card = 25 := by omega
  have hone : (Erdos64Syndrome.syndrome a S).card = 1 := by omega
  obtain ⟨r₀, hr₀⟩ := card_eq_one.mp hone
  exact ⟨hS, r₀, hr₀, saturated_complement a left right S hr₀ (by omega)⟩

open Classical Erdos64Bipartition Erdos64Parity in
/-- A square-free cubic bipartite graph of order `2*n` yields a nonempty cubic graph of
order at most `2*((2*n+1)/3)`, with every cycle lifting to twice its length. -/
theorem contraction_within_bound {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (regular : G.IsRegularOfDegree 3) (bip : G.IsBipartite)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W),
      Nonempty W ∧ H.IsRegularOfDegree 3 ∧ Fintype.card W ≤ 2 * ((Fintype.card V + 1) / 3) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2 * m) ⊑ G := by
  classical
  obtain ⟨P⟩ := exists_cubicBipartition bip regular
  let a := relation P.coloring
  let := P.nonemptyRight
  have no4' : ¬cycleGraph 4 ⊑ incidenceGraph a := fun h => no4 (h.trans P.iso.isContained)
  obtain ⟨S, positive, _, atMost⟩ :=
    Erdos64Syndrome.exists_subset_odd_card_le_one a P.cardEq P.rightDegree
  let odds := Erdos64Syndrome.syndrome a S
  change odds.card ≤ 1 at atMost
  have size : 2 * S.card ≤ 2 * ((Fintype.card V + 1) / 3) := by
    rw [P.cardVertices, P.cardEq]
    exact doubled_selected_card_bound a P.leftDegree P.rightDegree S atMost
  have evenOfNotMem (r : Right P.coloring) (h : r ∉ odds) :
      Even ((S.filter (fun l => a l r)).card) := by
    apply Nat.not_odd_iff_even.mp
    intro odd
    exact h (mem_filter.mpr ⟨mem_univ r, odd⟩)
  by_cases empty : odds = ∅
  · let hits (r : Right P.coloring) := S.filter (fun l => a l r)
    have two (r : Right P.coloring) (h : (hits r).Nonempty) : (hits r).card = 2 := by
      have bound : (hits r).card ≤ 3 := (card_le_card (filter_subset_filter _ (subset_univ S))).trans
        (P.rightDegree r).le
      exact card_two_of_even _ h bound (evenOfNotMem r (by simp [empty]))
    obtain ⟨Q, count, lift⟩ := contract_pairs a no4' S hits (fun _ => Subset.rfl) two
    have degree (x : S) : Q.degree x = 3 := by
      rw [count, ← P.leftDegree x.val]
      congr 1
      ext r
      simp [hits, a, x.property]
    refine ⟨S, inferInstance, Q, ⟨⟨positive.choose, positive.choose_spec⟩⟩, degree, ?_, ?_⟩
    · rw [Fintype.card_coe]
      omega
    · exact fun m hm h => (lift m hm h).trans P.iso.isContained
  · obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have rest (z : Right P.coloring) (different : z ≠ r) : Even ((S.filter (fun l => a l z)).card) :=
      evenOfNotMem z (fun hz => different ((Finset.card_le_one.mp atMost) z hz r hr))
    obtain ⟨z, Q, degree, other, carry⟩ := contract_singleton_syndrome a P.leftDegree P.rightDegree
      no4' S r (mem_filter.mp hr).2 rest
    obtain ⟨H, reg, lift⟩ := Erdos64Double.complete_defect Q z degree other
    refine ⟨S ⊕ S, inferInstance, H, ⟨Sum.inl z⟩, reg, ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_coe]
      omega
    · exact fun m hm h => (carry m hm (lift m hm h)).trans P.iso.isContained

open Classical in
/-- Cubic verification through a finite cutoff gives a larger cubic bipartite cutoff. -/
theorem cubic_bipartite_of_cubic_through {V : Type u} [Fintype V] [Nonempty V] {limit : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (regular : G.IsRegularOfDegree 3) (bip : G.IsBipartite)
    (order : Fintype.card V ≤ 3 * (limit / 2) + 1)
    (small : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W ≤ limit → H.IsRegularOfDegree 3 → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_cases h4 : cycleGraph 4 ⊑ G
  · exact ⟨2, le_rfl, h4⟩
  obtain ⟨W, inst, H, ne, hreg, size, lift⟩ := contraction_within_bound G regular bip h4
  let := inst
  let := ne
  have hsize : Fintype.card W ≤ limit := by omega
  obtain ⟨k, hk, hc⟩ := small W H hsize hreg
  have h3 : 3 ≤ 2^k := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)
  refine ⟨k+1, by omega, ?_⟩
  rw [pow_succ, Nat.mul_comm (2^k) 2]
  exact lift (2^k) h3 hc

/-- Cubic verification through order 48 implies cubic bipartite verification through order 72. -/
theorem cubic_bipartite_through_72_of_cubic_through_48 {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (regular : G.IsRegularOfDegree 3) (bip : G.IsBipartite)
    (order : Fintype.card V ≤ 72)
    (small : ∀ (W : Type u) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W ≤ 48 → H.IsRegularOfDegree 3 → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  cubic_bipartite_of_cubic_through G regular bip (by omega) small

end Erdos64Quantitative
