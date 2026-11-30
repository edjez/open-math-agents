import Mathlib

/-! A finite incidence bound for counting short-cycle projections with few outside marks. -/
namespace Erdos64.PortCounting
open Finset

variable {C V P : Type*}

/-- If a total count is at most B, at most B / k objects can each contribute k or more. -/
theorem few_hits (cycles : Finset C) (hits : C → ℕ) {k B : ℕ} (hk : 0 < k)
    (budget : ∑ c ∈ cycles, hits c ≤ B) :
    cycles.card - B / k ≤ (cycles.filter fun c => hits c < k).card := by
  classical
  let heavy := cycles.filter fun c => ¬ hits c < k
  have cost : heavy.card * k ≤ B := calc
    heavy.card * k = ∑ _c ∈ heavy, k := by simp
    _ ≤ ∑ c ∈ heavy, hits c := Finset.sum_le_sum fun c hc => by
      exact Nat.le_of_not_gt (Finset.mem_filter.mp hc).2
    _ ≤ ∑ c ∈ cycles, hits c := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ B := budget
  have count : heavy.card ≤ B / k := (Nat.le_div_iff_mul_le hk).2 cost
  have partition := Finset.card_filter_add_card_filter_not (s := cycles) (fun c => hits c < k)
  change (cycles.filter fun c => hits c < k).card + heavy.card = cycles.card at partition
  omega

/-- Each vertex independently chooses a port. An allowance uniform over the port at
that vertex bounds the number of cycles that can collect many outside marks. -/
theorem incidence_bound (cycles : Finset C) (vertices : Finset V)
    (omits : C → V → P → Bool) (mark : V → P) (allowance : V → ℕ)
    (cap : ∀ v ∈ vertices, ∀ p, (∑ c ∈ cycles, (omits c v p).toNat) ≤ allowance v)
    {k : ℕ} (hk : 0 < k) :
    cycles.card - (∑ v ∈ vertices, allowance v) / k ≤
      (cycles.filter fun c => (∑ v ∈ vertices, (omits c v (mark v)).toNat) < k).card := by
  apply few_hits _ _ hk
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun v hv => cap v hv (mark v)

/-- On a cubic girth-14 base with uniform omitted-incidence counts, the total
outside-mark budget is 14m/3 for m shortest cycles. At least ceil(m/15) have at
most four outside marks. The transit-window argument lifts each of them to length 64. -/
theorem uniform_girth14 (cycles : Finset C) (hits : C → ℕ)
    (uniform : 3 * (∑ c ∈ cycles, hits c) = 14 * cycles.card) :
    (cycles.card + 14) / 15 ≤ (cycles.filter fun c => hits c < 5).card := by
  have h := few_hits cycles hits (k := 5) (by decide) (Nat.le_refl _)
  omega

/-- Uniformity over the three ports at each vertex suffices. Each 14-cycle
supplies fourteen omitted incidences in total. -/
theorem uniform_ports (cycles : Finset C) (vertices : Finset V)
    (omits : C → V → Fin 3 → Bool) (mark : V → Fin 3) (freq : V → ℕ)
    (balanced : ∀ v ∈ vertices, ∀ p, (∑ c ∈ cycles, (omits c v p).toNat) = freq v)
    (length14 : ∀ c ∈ cycles, (∑ v ∈ vertices, ∑ p, (omits c v p).toNat) = 14) :
    (cycles.card + 14) / 15 ≤
      (cycles.filter fun c => (∑ v ∈ vertices, (omits c v (mark v)).toNat) < 5).card := by
  apply uniform_girth14
  have chosen : (∑ c ∈ cycles, ∑ v ∈ vertices, (omits c v (mark v)).toNat) =
      ∑ v ∈ vertices, freq v := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v hv => balanced v hv (mark v)
  rw [chosen, Finset.mul_sum]
  calc
    _ = ∑ v ∈ vertices, ∑ p : Fin 3, ∑ c ∈ cycles, (omits c v p).toNat := by
      apply Finset.sum_congr rfl
      intro v hv
      simp [balanced v hv, Nat.mul_comm]
    _ = ∑ c ∈ cycles, ∑ v ∈ vertices, ∑ p, (omits c v p).toNat := by
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := cycles)]
      rw [Finset.sum_comm]
    _ = 14 * cycles.card := by
      rw [Finset.sum_congr rfl length14]
      simp [Nat.mul_comm]

end Erdos64.PortCounting
