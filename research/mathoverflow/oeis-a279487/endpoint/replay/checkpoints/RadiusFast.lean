import CompactBridge
namespace CompactEndpoint
open PackedSubset

def uniform (s : Finset ℕ) (bound : ℤ) := ∀ j, |coeffOn s j| ≤ bound

theorem initial : uniform ∅ 1 := by
  intro j
  simp [coeffOn,weight]
  split <;> norm_num

theorem doubled {s : Finset ℕ} {i : ℕ} {M : ℤ} (hi : i ∉ s) (h : uniform s M) :
    uniform (insert i s) (M+M) := by
  intro j
  rw [coeff_insert hi]
  have hM := (abs_nonneg (coeffOn s j)).trans (h j)
  split_ifs
  · exact (abs_sub _ _).trans (add_le_add (h _) (h _))
  · simp; linarith [h j]

theorem separated {s : Finset ℕ} {i : ℕ} {M : ℤ} (hi : i ∉ s) (h : uniform s M)
    (gap : weight s < i^4) : uniform (insert i s) M := by
  intro j
  rw [coeff_insert hi]
  split_ifs with he
  · rw [coeff_above _ (gap.trans_le he),zero_sub,abs_neg]
    exact h _
  · simpa using h j

def countTail : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | t+1, i, n =>
    if n < i^4 then 1 else countTail t (i+1) n + countTail t (i+1) (n-i^4)

theorem count_pos (t i n : ℕ) : 0 < countTail t i n := by
  induction t generalizing i n with
  | zero => simp [countTail]
  | succ t ih => rw [countTail]; split <;> first | omega | exact Nat.add_pos_left (ih _ _) _

theorem tail_bound (g : ℕ → ℤ) (M : ℤ) (h : ∀ j, |g j| ≤ M)
    (t i n cap : ℕ) (hn : n ≤ cap) :
    |tailSum g t i n| ≤ M * countTail t i cap := by
  have hM := (abs_nonneg (g 0)).trans (h 0)
  induction t generalizing i n cap with
  | zero => simpa [tailSum,countTail] using h n
  | succ t ih =>
    rw [tailSum, countTail]
    split_ifs with h1 h2 h3
    · simpa using h n
    · have hp := count_pos t (i+1) cap
      have hp' : (1:ℤ) ≤ ((countTail t (i+1) cap + countTail t (i+1) (cap-i^4) : ℕ):ℤ) := by exact_mod_cast (by omega : 1 ≤ countTail t (i+1) cap + countTail t (i+1) (cap-i^4))
      have hh := mul_le_mul_of_nonneg_left hp' hM
      rw [mul_one] at hh
      exact (h n).trans hh
    · omega
    · push_cast
      rw [mul_add]
      exact (abs_sub _ _).trans (add_le_add (ih (i+1) n cap hn)
        (ih (i+1) (n-i^4) (cap-i^4) (Nat.sub_le_sub_right hn _)))

def insertAll (s : Finset ℕ) : List ℕ → Finset ℕ
  | [] => s
  | i::is => insertAll (insert i s) is

def good (s : Finset ℕ) : List ℕ → Bool
  | [] => true
  | i::is => decide (i ∉ s ∧ weight s < i^4) && good (insert i s) is

theorem good_uniform {s : Finset ℕ} {M : ℤ} (is : List ℕ) (hu : uniform s M)
    (hg : good s is = true) : uniform (insertAll s is) M := by
  induction is generalizing s with
  | nil => exact hu
  | cons i is ih =>
    have hh := Bool.and_eq_true_iff.mp hg
    obtain ⟨hi,hw⟩ := of_decide_eq_true hh.1
    exact ih (separated hi hu hw) hh.2

theorem rest_uniform {s : Finset ℕ} {M : ℤ} (is : List ℕ) (hu : uniform s M) :
    uniform (insertAll s is) (2^is.length*M) := by
  induction is generalizing s M with
  | nil => simpa [insertAll] using hu
  | cons i is ih =>
    by_cases hi : i ∈ s
    · have hh := ih hu
      rw [insertAll, Finset.insert_eq_of_mem hi]
      intro j
      have h := hh j
      rw [List.length_cons,pow_succ]
      have := abs_nonneg (coeffOn (insertAll s is) j)
      linarith
    · have hh := ih (doubled hi hu)
      simpa [insertAll,pow_succ,mul_add,mul_assoc,two_mul] using hh

def super : List ℕ := [1,2,3,4,5,6,7,9,11,13,16,19,23,27,33,39]
def other : List ℕ := (List.range' 1 44).filter (fun i => !super.contains i)

theorem low : uniform (indices 44) (2^28) := by
  have hs := good_uniform super initial (by decide +kernel)
  have ho := rest_uniform other hs
  have hset : insertAll (insertAll ∅ super) other = indices 44 := by decide +kernel
  have hlen : other.length = 28 := by decide +kernel
  rw [hset,hlen,mul_one] at ho
  exact ho

set_option maxHeartbeats 0 in
theorem count_cert : countTail 45 45 64674419 = 227415 := by decide +kernel

theorem radius (j : ℕ) (hj : j ≤ 64674419) :
    |coeffOn (indices 89) j| ≤ 2^28 * 227415 := by
  have hbase : ∀ i ∈ indices 44, i < 45 := fun i hi => by have := (Finset.mem_Icc.mp hi).2; omega
  have hr : remaining (indices 44) 45 45 = indices 89 := by decide +kernel
  have ht := tail_bound (coeffOn (indices 44)) (2^28) low 45 45 j 64674419 hj
  rw [tailSum_correct _ _ _ _ hbase, hr, count_cert] at ht
  exact ht

end CompactEndpoint
