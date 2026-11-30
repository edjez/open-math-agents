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


def full (w : Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | k+1 =>
    let pair := full w k
    let shift := w * (k+1)^4
    (pair.1 + (pair.2 <<< shift), pair.2 + (pair.1 <<< shift))

inductive Tree where
  | leaf (value : Nat)
  | node (left right : Tree)

def tree (w chunk : Nat) : Nat → Nat → Tree
  | 0, x => .leaf x
  | d+1, x =>
    let bits := w * (chunk <<< d)
    .node (tree w chunk d (x &&& ((1 <<< bits)-1))) (tree w chunk d (x >>> bits))

def digit (w chunk : Nat) : Nat → Tree → Nat → Nat
  | _, .leaf x, n => (x >>> (n*w)) &&& ((1 <<< w)-1)
  | 0, .node _ _, _ => 0
  | d+1, .node l r, n =>
    let len := chunk <<< d
    if n < len then digit w chunk d l n else digit w chunk d r (n-len)

def tailSum (get : Nat → Int) : Nat → Nat → Nat → Int
  | 0, _, n => get n
  | t+1, i, n =>
    let w := i^4
    if n < w then get n else
    tailSum get t (i+1) n - tailSum get t (i+1) (n-w)

def check (n low high depth chunk : Nat) : Bool :=
  let w := low+1
  let pair := full w low
  let et := tree w chunk depth pair.1
  let ot := tree w chunk depth pair.2
  let get := fun i => if i < chunk <<< depth then
    (digit w chunk depth et i : Int) - (digit w chunk depth ot i : Int) else 0
  tailSum get (high-low) (low+1) n == 0


theorem full_eq (w k : ℕ) : full w k = (total (2^w) k false,total (2^w) k true) := by
  induction k with
  | zero => simp [full,total,indices,parity,weight]
  | succ k ih => simp only [full, ih, total_succ, Bool.not_true, Bool.not_false, Nat.shiftLeft_eq, pow_mul]

theorem crop_digit (b x n len : ℕ) (h : n < len) :
    x % b^len / b^n % b = x / b^n % b := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self x (b^n) b]
  rw [Nat.mod_mod_of_dvd]
  simpa [pow_succ] using (pow_dvd_pow b (show n+1 ≤ len by omega))

theorem tree_digit (w chunk d x n : ℕ) (hn : n < chunk <<< d) :
    digit w chunk d (tree w chunk d x) n = x / (2^w)^n % 2^w := by
  induction d generalizing n x with
  | zero => simp [digit,tree,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.and_two_pow_sub_one_eq_mod,pow_mul, Nat.mul_comm]
  | succ d ih =>
    let len := chunk <<< d
    have hlen : chunk <<< (d+1) = len + len := by simp [len,Nat.shiftLeft_eq,pow_succ]; ring
    have hsh : 2 ^ (w * len) = (2^w)^len := pow_mul .. 
    change (if n < len then digit w chunk d (tree w chunk d (x &&& ((1 <<< (w*len))-1))) n
      else digit w chunk d (tree w chunk d (x >>> (w*len))) (n-len)) = _
    split_ifs with h
    · rw [ih _ _ h]
      simp only [Nat.shiftLeft_eq,one_mul, Nat.and_two_pow_sub_one_eq_mod]
      rw [hsh]
      exact crop_digit _ _ _ _ h
    · have hlt : n-len < chunk <<< d := by change n-len < len; omega
      rw [ih _ _ hlt, Nat.shiftRight_eq_div_pow,hsh, Nat.div_div_eq_div_mul, ← pow_add]
      congr 3
      omega

def coeffOn (s : Finset ℕ) (n : ℕ) : ℤ :=
  ∑ t ∈ s.powerset, if weight t = n then (-1 : ℤ)^t.card else 0

theorem coeff_insert {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (n : ℕ) :
    coeffOn (insert i s) n = coeffOn s n - if i^4 ≤ n then coeffOn s (n-i^4) else 0 := by
  unfold coeffOn
  rw [Finset.sum_powerset_insert hi]
  by_cases h : i^4 ≤ n
  · rw [if_pos h,sub_eq_add_neg,← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have hni : i ∉ t := fun hx => hi (Finset.mem_powerset.mp ht hx)
    have hw : weight (insert i t) = weight t + i^4 := by simp [weight,hni,Nat.add_comm]
    have he : weight t + i^4 = n ↔ weight t = n-i^4 := by omega
    rw [hw, Finset.card_insert_of_notMem hni, pow_succ (-1 : ℤ) t.card]
    by_cases ha : weight t = n-i^4
    · rw [if_pos (he.mpr ha), if_pos ha]; ring
    · rw [if_neg (fun h => ha (he.mp h)), if_neg ha, neg_zero]
  · rw [if_neg h, sub_zero, add_eq_left]
    apply Finset.sum_eq_zero
    intro t ht
    have hni : i ∉ t := fun hx => hi (Finset.mem_powerset.mp ht hx)
    have hw : weight (insert i t) = weight t + i^4 := by simp [weight,hni,Nat.add_comm]
    rw [if_neg (by omega)]


def remaining (base : Finset ℕ) (i t : ℕ) := base ∪ Finset.Ico i (i+t)

theorem remaining_succ (base : Finset ℕ) (i t : ℕ) :
    remaining base i (t+1) = insert i (remaining base (i+1) t) := by
  ext j
  simp only [remaining, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert]
  by_cases h : j ∈ base
  · simp [h]
  · simp only [h, false_or]; omega

theorem coeff_sparse_tail (base : Finset ℕ) (i t n : ℕ) (ht : n < i^4) :
    coeffOn (remaining base i t) n = coeffOn base n := by
  unfold coeffOn
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨fun j hj => ?_,h⟩
    rcases Finset.mem_union.mp (hs hj) with u|v
    · exact u
    · have hle : i^4 ≤ j^4 := Nat.pow_le_pow_left (Finset.mem_Ico.mp v).1 4
      have hx : j^4 ≤ weight s := Finset.single_le_sum (f := fun j : ℕ => j^4) (fun _ _ => Nat.zero_le _) hj
      omega
  · rintro ⟨hs,h⟩
    exact ⟨fun j hj => Finset.mem_union_left _ (hs hj),h⟩

theorem tailSum_correct (base : Finset ℕ) (i t n : ℕ) (hi : ∀ j ∈ base, j < i) :
    tailSum (coeffOn base) t i n = coeffOn (remaining base i t) n := by
  induction t generalizing i n with
  | zero => simp [tailSum,remaining]
  | succ t ih =>
    rw [tailSum]
    split_ifs with h
    · exact (coeff_sparse_tail _ _ _ _ h).symm
    · have hstep : ∀ j ∈ base, j < i + 1 := fun j hj => Nat.lt_succ_of_lt (hi j hj)
      have hn : i ∉ remaining base (i+1) t := by
        intro hc
        rcases Finset.mem_union.mp hc with hx|hx
        · exact (lt_irrefl i) (hi i hx)
        · have := (Finset.mem_Ico.mp hx).1; omega
      rw [ih _ _ hstep, ih _ _ hstep, remaining_succ, coeff_insert hn, if_pos (by omega)]


theorem low_coeff (k n : ℕ) :
    coeffOn (indices k) n =
      (total (2^(k+1)) k false / (2^(k+1))^n % 2^(k+1) : ℕ) -
      ((total (2^(k+1)) k true / (2^(k+1))^n % 2^(k+1) : ℕ) : ℤ) := by
  have hb : 2^k < 2^(k+1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hp : 0 < 2^(k+1) := by positivity
  rw [coeffOn, ← Finset.sum_filter, signed_sum, total_digit _ _ _ hp hb, total_digit _ _ _ hp hb]

theorem coeff_above (s : Finset ℕ) {n : ℕ} (h : weight s < n) : coeffOn s n = 0 := by
  unfold coeffOn
  apply Finset.sum_eq_zero
  intro t ht
  have hw : weight t ≤ weight s := Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powerset.mp ht) (by intros; omega)
  rw [if_neg (by omega)]

theorem split_sound (n low high d chunk : ℕ) (hlo : low ≤ high) (hhi : high ≤ n)
    (hd : weight (indices low) < chunk <<< d) (hcut : n < (high+1)^4)
    (hc : check n low high d chunk = true) :
    ∑ s ∈ (indices n).powerset.filter (fun t => weight t = n), (-1 : ℤ)^s.card = 0 := by
  let w := low+1
  have hget (j : ℕ) :
      (if j < chunk <<< d then
          (digit w chunk d (tree w chunk d (full w low).1) j : ℤ) -
          (digit w chunk d (tree w chunk d (full w low).2) j : ℤ)
        else 0) = coeffOn (indices low) j := by
    split_ifs with h
    · rw [tree_digit _ _ _ _ _ h,tree_digit _ _ _ _ _ h,full_eq,low_coeff]
    · exact (coeff_above _ (by omega)).symm
  unfold check at hc
  change (tailSum _ (high-low) (low+1) n == 0) = true at hc
  have eg := funext hget
  dsimp [w] at eg
  rw [eg, beq_iff_eq] at hc
  have hi : ∀ j ∈ indices low, j < low+1 := fun j hj => Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2
  rw [tailSum_correct _ _ _ _ hi] at hc
  have he : remaining (indices low) (low+1) (high-low) = indices high := by
    ext j
    simp only [remaining, indices, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [he,coeffOn, ← Finset.sum_filter] at hc
  rw [cutoff hhi hcut]
  exact hc

example : ∑ s ∈ (indices 788).powerset.filter (fun t => weight t = 788), (-1 : ℤ)^s.card = 0 :=
  split_sound 788 4 5 4 32 (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
#print axioms split_sound
end PackedSubset
