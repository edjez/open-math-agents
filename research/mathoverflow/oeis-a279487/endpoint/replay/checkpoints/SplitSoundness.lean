import CompactBridge

namespace CompactEndpoint
open PackedSubset

theorem coeff_reverse (s : Finset ℕ) (n : ℕ) (hn : n ≤ weight s) :
    coeffOn s (weight s-n) = (-1:ℤ)^s.card * coeffOn s n := by
  classical
  unfold coeffOn
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun t => s \ t) (fun t => s \ t) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset
  · exact fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h)
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h)
  · intro t ht
    have hs := Finset.mem_powerset.mp ht
    have hw : weight (s \ t) + weight t = weight s := Finset.sum_sdiff hs
    have hc := Finset.card_sdiff_add_card_eq_card hs
    have he : weight t = weight s-n ↔ weight (s \ t) = n := by omega
    by_cases h : weight (s \ t) = n
    · rw [if_pos (he.mpr h), if_pos h, ← hc, pow_add, mul_comm ((-1:ℤ)^(s \ t).card),
        mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp
    · rw [if_neg (he.not.mpr h), if_neg h, mul_zero]

theorem centered_packed (w len k i : ℕ) (hw : 0 < w) (hi : i < len)
    (bound : ∀ j < len, 0 ≤ (-1:ℤ)^k * coeffOn (indices k) j + (2^(w-1):ℕ) ∧
      (-1:ℤ)^k * coeffOn (indices k) j + (2^(w-1):ℕ) < (2^w:ℕ)) :
    let mask := (1 <<< (w*len))-1
    let x := (polynomial w mask k + (mask / ((1 <<< w)-1))*(1 <<< (w-1))) &&& mask
    x / (2^w)^i % (2^w) = ((-1:ℤ)^k * coeffOn (indices k) i + (2^(w-1):ℕ)).toNat := by
  dsimp only
  rw [polynomial_eq _ _ _ hw (by omega)]
  simp only [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  rw [pow_mul 2 w len]
  exact center_digit (one_lt_pow₀ (by decide) hw.ne') hi bound

end CompactEndpoint
