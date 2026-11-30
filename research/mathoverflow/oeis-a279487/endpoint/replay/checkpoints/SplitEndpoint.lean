import RadiusFast
import SplitSoundness
import SplitPilot

namespace CompactEndpoint
open PackedSubset

theorem bound_low_packed (j : ℕ) (_ : j < lowLength) :
    0 ≤ (-1:ℤ)^44 * coeffOn (indices 44) j + (2^(lowWidth-1):ℕ) ∧
    (-1:ℤ)^44 * coeffOn (indices 44) j + (2^(lowWidth-1):ℕ) < (2^lowWidth:ℕ) := by
  have h := abs_le.mp (low j)
  norm_num [lowWidth] at h ⊢
  omega

theorem lowAt_correct (i : ℕ) : lowAt i = coeffOn (indices 44) i := by
  have hd : weight (indices 44) = 34885686 := by decide +kernel
  by_cases hi : i ≤ 34885686
  · let j := min i (34885686-i)
    have hj : j < lowLength := by
      change min i (34885686-i) < 17442844
      omega
    have ht : j < (2048 <<< 14) := by
      change j < 33554432
      change j < 17442844 at hj
      omega
    have hp := centered_packed lowWidth lowLength 44 j (by decide) hj bound_low_packed
    change lowValue / (2^lowWidth)^j % (2^lowWidth) = _ at hp
    unfold lowAt
    rw [if_pos hi, frozenTree_correct, lowTree, tree_digit _ _ _ _ _ ht, hp]
    rw [Int.toNat_of_nonneg (bound_low_packed j hj).1]
    have hs : (-1:ℤ)^(indices 44).card = 1 := by decide +kernel
    have hj' : coeffOn (indices 44) j = coeffOn (indices 44) i := by
      by_cases he : i ≤ 34885686-i
      · dsimp only [j]
        rw [min_eq_left he]
      · dsimp only [j]
        rw [min_eq_right (by omega), ← hd]
        rw [coeff_reverse _ _ (by omega), hs, one_mul]
    rw [hj']
    norm_num [lowWidth, lowMid, Nat.shiftLeft_eq, Int.shiftLeft_eq]
  · rw [lowAt, if_neg hi, coeff_above _ (by omega)]

theorem endpoint_coeff (h : tailSum lowAt 45 45 64674419 = 0) : coeffOn (indices 89) 64674419 = 0 := by
  have hlt : ∀ i ∈ indices 44, i < 45 := fun i hi => Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2
  have he : remaining (indices 44) 45 45 = indices 89 := by decide +kernel
  rw [funext lowAt_correct, tailSum_correct _ _ _ _ hlt, he] at h
  exact h

theorem endpoint_subset (h : tailSum lowAt 45 45 64674419 = 0) :
    ∑ s ∈ (indices 64674419).powerset.filter (fun t => weight t = 64674419), (-1:ℤ)^s.card = 0 := by
  rw [cutoff (k:=89) (by decide) (by decide)]
  simpa only [coeffOn, ← Finset.sum_filter] using endpoint_coeff h

end CompactEndpoint
