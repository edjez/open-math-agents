import Mathlib

namespace PackedSubset


def lsh (x n : Nat) := (x <<< (n / 2)) <<< (n - n / 2)
def rsh (x n : Nat) := (x >>> (n / 2)) >>> (n - n / 2)

def packed (width mask : Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | k+1 =>
    let p := packed width mask k
    let shift := width * (k+1)^4
    ((p.1 + (lsh p.2 shift)) &&& mask, (p.2 + (lsh p.1 shift)) &&& mask)

def test (n top : Nat) : Bool :=
  let width := top+1
  let mask := (lsh 1 (width*(n+1))) - 1
  let pair := packed width mask top
  (rsh pair.1 (width*n)) == (rsh pair.2 (width*n))



/-- If the base exceeds the number of terms, a digit of a sum of powers counts
the terms with precisely that exponent. -/
theorem digit_counts {α : Type*} (s : Finset α) (w : α → ℕ) (b n : ℕ)
    (hb : 0 < b) (hcard : s.card < b) :
    (∑ x ∈ s, b ^ w x) / b ^ n % b = (s.filter (fun x => w x = n)).card := by
  classical
  let lo := s.filter (fun x => w x < n)
  let eq := s.filter (fun x => w x = n)
  let hi := s.filter (fun x => n < w x)
  have hn : 0 < b ^ n := pow_pos hb _
  have hlo : (∑ x ∈ lo, b ^ w x) < b ^ n := by
    cases n with
    | zero => simp [lo]
    | succ k =>
      calc
        (∑ x ∈ lo, b ^ w x) ≤ lo.card • b ^ k := Finset.sum_le_card_nsmul _ _ _ (fun x hx =>
          Nat.pow_le_pow_right hb (by have := (Finset.mem_filter.mp hx).2; omega))
        _ < b * b ^ k := by
          simpa [nsmul_eq_mul] using (Nat.mul_lt_mul_of_pos_right ((Finset.card_filter_le _ _).trans_lt hcard) (pow_pos hb k))
        _ = b ^ (k+1) := by rw [pow_succ, Nat.mul_comm]
  have heq : (∑ x ∈ eq, b ^ w x) = b ^ n * eq.card := by
    rw [Finset.sum_eq_card_nsmul (b := b^n) (fun _ hx => by rw [(Finset.mem_filter.mp hx).2])]
    simp [Nat.mul_comm]
  obtain ⟨q,hq⟩ : b ^ (n+1) ∣ (∑ x ∈ hi, b ^ w x) :=
    Finset.dvd_sum (fun x hx => pow_dvd_pow b (by have := (Finset.mem_filter.mp hx).2; omega))
  have hsplit : (∑ x ∈ s, b ^ w x) =
      (∑ x ∈ lo, b ^ w x) + (∑ x ∈ eq, b ^ w x) + ∑ x ∈ hi, b ^ w x := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases lt_trichotomy (w x) n with h|h|h <;> simp [*, Nat.ne_of_lt, Nat.ne_of_gt] <;> omega
  rw [hsplit, heq, hq, pow_succ, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  exact (Finset.card_filter_le _ _).trans_lt hcard



def indices (k : ℕ) := Finset.Icc 1 k
def weight (s : Finset ℕ) := ∑ i ∈ s, i ^ 4
def parity (s : Finset ℕ) : Bool := s.card % 2 == 1

def total (b k : ℕ) (odd : Bool) : ℕ :=
  ∑ s ∈ (indices k).powerset, if parity s = odd then b ^ weight s else 0

theorem indices_succ (k : ℕ) : indices (k+1) = insert (k+1) (indices k) := by
  ext i
  simp only [indices,Finset.mem_Icc,Finset.mem_insert]
  omega

theorem parity_insert {s : Finset ℕ} {i : ℕ} (h : i ∉ s) : parity (insert i s) = !parity s := by
  simp only [parity, Finset.card_insert_of_notMem h]
  by_cases he : s.card % 2 = 1
  · have hnew : (s.card + 1) % 2 ≠ 1 := by omega
    simp [he, hnew]
  · have hnew : (s.card + 1) % 2 = 1 := by omega
    simp [he, hnew]

theorem total_succ (b k : ℕ) (odd : Bool) : total b (k+1) odd =
    total b k odd + total b k (!odd) * b ^ ((k+1)^4) := by
  have hn : k+1 ∉ indices k := by simp [indices]
  unfold total
  rw [indices_succ, Finset.sum_powerset_insert hn, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  have h : k+1 ∉ s := fun hc => hn (Finset.mem_powerset.mp hs hc)
  have hw : weight (insert (k+1) s) = weight s + (k+1)^4 := by simp [weight, h, Nat.add_comm]
  rw [parity_insert h, hw, pow_add]
  cases odd <;> cases parity s <;> simp

theorem cutoff {n k : ℕ} (hkn : k ≤ n) (hw : n < (k+1)^4) :
    (indices n).powerset.filter (fun s => weight s = n) =
      (indices k).powerset.filter (fun s => weight s = n) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨fun i hi => ?_, h⟩
    obtain ⟨hpos, _⟩ := Finset.mem_Icc.mp (hs hi)
    apply Finset.mem_Icc.mpr
    refine ⟨hpos, ?_⟩
    have hb : i ^ 4 ≤ weight s := Finset.single_le_sum (f := fun x : ℕ => x^4) (fun _ _ => Nat.zero_le _) hi
    by_contra! hn
    have hki : (k+1)^4 ≤ i^4 := Nat.pow_le_pow_left hn 4
    exact (Nat.not_lt_of_ge (hki.trans (h ▸ hb))) hw
  · rintro ⟨hs, h⟩
    refine ⟨fun i hi => ?_, h⟩
    obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp (hs hi)
    exact Finset.mem_Icc.mpr ⟨ha, hb.trans hkn⟩

theorem signed_sum (s : Finset (Finset ℕ)) :
    ∑ t ∈ s, (-1 : ℤ)^t.card =
      ((s.filter (fun t => parity t = false)).card : ℤ) - (s.filter (fun t => parity t = true)).card := by
  have hpar (t : Finset ℕ) : (-1 : ℤ)^t.card = if parity t then -1 else 1 := by
    rw [← Nat.mod_add_div t.card 2, pow_add, pow_mul]
    simp only [Int.reduceNeg, even_two, Even.neg_pow, one_pow, mul_one]
    have h : t.card % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (show t.card % 2 = 0 ∨ t.card % 2 = 1 by omega) with ht|ht <;> simp [parity, ht]
  simp only [hpar, Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  cases parity t <;> simp


theorem lsh_eq (x n : ℕ) : lsh x n = x * 2 ^ n := by
  unfold lsh
  rw [← Nat.shiftLeft_add, Nat.add_sub_of_le (Nat.div_le_self ..), Nat.shiftLeft_eq]

theorem rsh_eq (x n : ℕ) : rsh x n = x / 2 ^ n := by
  unfold rsh
  rw [← Nat.shiftRight_add, Nat.add_sub_of_le (Nat.div_le_self ..), Nat.shiftRight_eq_div_pow]

theorem packed_eq (width cap k : ℕ) (hc : 0 < cap) :
    packed width (2 ^ cap - 1) k =
      (total (2^width) k false % 2^cap, total (2^width) k true % 2^cap) := by
  induction k with
  | zero =>
    have h : 1 < 2 ^ cap := Nat.one_lt_pow (by omega) (by decide)
    simp [packed, total, indices, parity, weight, Nat.mod_eq_of_lt h]
  | succ k ih =>
    rw [packed, ih, total_succ, total_succ]
    apply Prod.ext <;> simp only [lsh_eq, Nat.and_two_pow_sub_one_eq_mod, Bool.not_false, Bool.not_true,
      ← pow_mul, Nat.add_mod, Nat.mod_mod, Nat.mul_mod]

theorem total_digit (b k n : ℕ) (hb : 0 < b) (hcard : 2 ^ k < b) (odd : Bool) :
    total b k odd / b^n % b = (((indices k).powerset.filter (fun t => weight t = n)).filter
      (fun t => parity t = odd)).card := by
  rw [total, ← Finset.sum_filter, digit_counts _ _ _ _ hb]
  · congr 1
    ext t
    simp only [Finset.mem_filter]
    tauto
  · calc
      _ ≤ (indices k).powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ k := by simp [indices,Nat.card_Icc]
      _ < b := hcard

theorem test_sound (n k : ℕ) (ht : test n k = true) :
    ∑ s ∈ (indices k).powerset.filter (fun t => weight t = n), (-1 : ℤ) ^ s.card = 0 := by
  have hc : 0 < (k+1)*(n+1) := Nat.mul_pos (by omega) (by omega)
  have hb : 2^k < 2^(k+1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hp : 0 < 2^(k+1) := by positivity
  unfold test at ht
  simp only [lsh_eq, one_mul, packed_eq _ _ _ hc, rsh_eq, beq_iff_eq] at ht
  have hpow : 2 ^ ((k+1)*(n+1)) = (2^(k+1))^n * (2^(k+1)) := by rw [pow_mul, pow_succ (2^(k+1)) n]
  rw [hpow, pow_mul 2 (k+1) n] at ht
  simp only [Nat.mod_mul_right_div_self] at ht
  rw [total_digit _ _ _ hp hb, total_digit _ _ _ hp hb] at ht
  rw [signed_sum, ht, sub_self]


/-- The boolean endpoint check implies the exact signed subset-sum coefficient. -/
theorem coefficient_of_test (n k : ℕ) (hkn : k ≤ n) (hn : n < (k+1)^4) (h : test n k = true) :
    ∑ s ∈ (indices n).powerset.filter (fun t => weight t = n), (-1 : ℤ)^s.card = 0 := by
  rw [cutoff hkn hn]
  exact test_sound n k h

/-- Example at a nontrivial zero of the same generating function. -/
example : ∑ s ∈ (indices 788).powerset.filter (fun t => weight t = 788), (-1 : ℤ)^s.card = 0 :=
  coefficient_of_test 788 5 (by decide) (by decide) (by decide +kernel)
#print axioms PackedSubset.coefficient_of_test
end PackedSubset
