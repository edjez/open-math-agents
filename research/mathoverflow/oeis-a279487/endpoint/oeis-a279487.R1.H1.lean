import OMAReductions.R_oeis_a279487_R1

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
end PackedSubset

namespace CompactEndpoint
open PackedSubset

def polynomial (w mask : Nat) : Nat → Nat
  | 0 => 1
  | k+1 =>
    let p := polynomial w mask k
    ((p <<< (w*(k+1)^4)) - p) &&& mask

def raw (b : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => raw b k * (b^((k+1)^4)-1)

theorem polynomial_eq (w len k : ℕ) (hw : 0 < w) (hl : 0 < len) :
    polynomial w ((1 <<< (w*len))-1) k = raw (2^w) k % (2^w)^len := by
  have hb : 1 < (2^w)^len := one_lt_pow₀ (one_lt_pow₀ (by decide) (by omega)) (by omega)
  induction k with
  | zero => simp [polynomial,raw,Nat.mod_eq_of_lt hb]
  | succ k ih =>
    have he (q x : ℕ) (hx : 0 < x) : q*x-q = q*(x-1) := by
      rw [Nat.mul_sub, Nat.mul_one]
    rw [polynomial,ih, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
      pow_mul, pow_mul, he _ _ (by positivity), raw, Nat.mod_mul_mod]

def encode (b L : ℕ) (f : ℕ → ℕ) := ∑ j ∈ Finset.range L, f j * b^j

theorem encode_head (b L : ℕ) (f : ℕ → ℕ) :
    encode b (L+1) f = f 0 + b * encode b L (fun j => f (j+1)) := by
  rw [encode,Finset.sum_range_succ',encode,Finset.mul_sum,add_comm]
  simp only [pow_zero,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intros
  rw [pow_succ]
  ring

theorem encode_digit (b L j : ℕ) (f : ℕ → ℕ) (hb : 0 < b) (hf : ∀ i, f i < b)
    (hj : j < L) : encode b L f / b^j % b = f j := by
  induction j generalizing L f with
  | zero =>
    cases L with
    | zero => omega
    | succ L => simp [encode_head, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
  | succ j ih =>
    cases L with
    | zero => omega
    | succ L =>
      rw [encode_head, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (hf 0), zero_add]
      exact ih L (fun i => f (i+1)) (fun i => hf (i+1)) (by omega)

theorem bias_eq (b mid len : ℕ) (hb : 1 < b) :
    ((b^len-1)/(b-1))*mid = ∑ j ∈ Finset.range len, mid*b^j := by
  rw [Nat.div_eq_of_eq_mul_left (show 0 < b-1 by omega) (geom_sum_mul_of_one_le (by omega : 1 ≤ b) len).symm,
    Nat.mul_comm,Finset.mul_sum]

theorem sign_eval (b k : ℕ) (hb : 0 < b) :
    (raw b k : ℤ) = (-1 : ℤ)^k *
      (∑ t ∈ (indices k).powerset, (-1 : ℤ)^t.card * (b:ℤ)^weight t) := by
  induction k with
  | zero => simp [raw,indices,weight]
  | succ k ih =>
    have hn : k+1 ∉ indices k := by simp [indices]
    rw [raw,Nat.cast_mul,Int.ofNat_sub (Nat.one_le_pow _ _ hb), Nat.cast_pow,Nat.cast_one,
      ih,indices_succ,Finset.sum_powerset_insert hn]
    have hi :
        ∑ t ∈ (indices k).powerset, (-1:ℤ)^(insert (k+1) t).card * (b:ℤ)^weight (insert (k+1) t) =
        -(∑ t ∈ (indices k).powerset, (-1:ℤ)^t.card * (b:ℤ)^weight t) * b^((k+1)^4) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      have hn' : k+1 ∉ t := fun h => hn (Finset.mem_powerset.mp ht h)
      have hwt : weight (insert (k+1) t) = weight t + (k+1)^4 := by simp [weight,hn',add_comm]
      rw [Finset.card_insert_of_notMem hn', hwt, pow_succ, pow_add]
      ring
    rw [hi,pow_succ]
    ring

theorem evaluate_truncated (s : Finset ℕ) (b len : ℕ) :
    (∑ t ∈ s.powerset, (-1:ℤ)^t.card * (b:ℤ)^weight t) ≡
    (∑ i ∈ Finset.range len, coeffOn s i * (b:ℤ)^i) [ZMOD (b:ℤ)^len] := by
  classical
  have grouped : (∑ i ∈ Finset.range len, coeffOn s i * (b:ℤ)^i) =
      ∑ t ∈ s.powerset, if weight t < len then (-1:ℤ)^t.card * (b:ℤ)^weight t else 0 := by
    simp only [coeffOn,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp [Finset.sum_ite_eq]
  rw [grouped,Int.modEq_iff_dvd,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro t _
  split_ifs with h
  · simp
  · rw [zero_sub, dvd_neg]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : len ≤ weight t)) _

theorem coeff_bounds (k i : ℕ) :
    -(2:ℤ)^k ≤ coeffOn (indices k) i ∧ coeffOn (indices k) i ≤ (2:ℤ)^k := by
  rw [coeffOn,← Finset.sum_filter,signed_sum]
  let s := ((indices k).powerset.filter (fun t => weight t = i))
  have hs : s.card ≤ 2^k := (Finset.card_filter_le _ _).trans_eq (by simp [indices,Nat.card_Icc])
  have he : (s.filter (fun t => parity t = false)).card ≤ 2^k := (Finset.card_filter_le _ _).trans hs
  have ho : (s.filter (fun t => parity t = true)).card ≤ 2^k := (Finset.card_filter_le _ _).trans hs
  have he' : ((s.filter (fun t => parity t = false)).card:ℤ) ≤ (2:ℤ)^k := by exact_mod_cast he
  have ho' : ((s.filter (fun t => parity t = true)).card:ℤ) ≤ (2:ℤ)^k := by exact_mod_cast ho
  change -_ ≤ ((s.filter _).card : ℤ) - (s.filter _).card ∧ _ ≤ _
  dsimp [s] at he' ho' ⊢
  omega


theorem mod_sum_mul_const (c n : ℤ) {x y : ℤ} (h : x ≡ y [ZMOD n]) :
    c*x ≡ c*y [ZMOD n] := (Int.ModEq.refl c).mul h

theorem raw_congr (b k len : ℕ) (hb : 0 < b) :
    (raw b k : ℤ) ≡
      ∑ i ∈ Finset.range len, (((-1 : ℤ)^k) * coeffOn (indices k) i) * (b:ℤ)^i
      [ZMOD (b:ℤ)^len] := by
  rw [sign_eval b k hb]
  have h := (Int.ModEq.refl ((-1:ℤ)^k)).mul (evaluate_truncated (indices k) b len)
  simpa [Finset.mul_sum, mul_assoc] using h

theorem center_digit {b mid k len j : ℕ} (hb : 1 < b) (hj : j < len)
    (bound : ∀ i < len, 0 ≤ (((-1 : ℤ)^k)*coeffOn (indices k) i + mid) ∧
      (((-1 : ℤ)^k)*coeffOn (indices k) i + mid) < b) :
    ((((raw b k % b^len) + ((b^len-1)/(b-1))*mid) % b^len) / b^j % b : ℕ) =
      (((-1 : ℤ)^k)*coeffOn (indices k) j + mid).toNat := by
  let f := fun i => if i < len then (((-1:ℤ)^k)*coeffOn (indices k) i + mid).toNat else 0
  have hf : ∀ i, f i < b := by
    intro i
    by_cases hi : i < len
    · simp only [f, if_pos hi]
      have := (bound i hi).2
      omega
    · simp [f,hi]; omega
  have hnum (i : ℕ) (hi : i < len) : (f i : ℤ) = (-1:ℤ)^k * coeffOn (indices k) i + mid := by
    simp [f,hi,Int.toNat_of_nonneg (bound i hi).1]
  have hc := raw_congr b k len (by omega)
  let a := ((b^len-1)/(b-1))*mid
  have hs : (encode b len f : ℤ) = (∑ i ∈ Finset.range len,
      ((-1:ℤ)^k * coeffOn (indices k) i)*(b:ℤ)^i) + a := by
    have ha : a = ∑ j ∈ Finset.range len, mid*b^j := bias_eq b mid len hb
    rw [ha, encode]
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hnum i (Finset.mem_range.mp hi)]
    ring
  have hh := hc.add (Int.ModEq.refl (a : ℤ))
  rw [← hs] at hh
  change ((raw b k : ℤ) + a) % (b:ℤ)^len = (encode b len f : ℤ) % (b:ℤ)^len at hh
  have hn : (raw b k + a) % b^len = encode b len f % b^len := by exact_mod_cast hh
  change ((raw b k % b^len + a) % b^len) / b^j % b = _
  rw [Nat.mod_add_mod,hn,PackedSubset.crop_digit _ _ _ _ hj,encode_digit _ _ _ _ (by omega) hf hj]
  simp [f,hj]

end CompactEndpoint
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

end CompactEndpoint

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

namespace CompactEndpoint
open PackedSubset

deriving instance Lean.ToExpr for PackedSubset.Tree

def lowWidth : ℕ := 30
def lowLength : ℕ := 17442844
def lowMask : ℕ := (1 <<< (lowWidth*lowLength))-1
def lowMid : ℕ := 1 <<< (lowWidth-1)

def lowValue : ℕ :=
  (polynomial lowWidth lowMask 44 + (lowMask / ((1 <<< lowWidth)-1))*lowMid) &&& lowMask

def lowTree : Tree := tree lowWidth 2048 14 lowValue

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def frozenTree : Tree := eval% lowTree

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem frozenTree_correct : frozenTree = lowTree := rfl

def lowAt (i : ℕ) : ℤ :=
  if i ≤ 34885686 then
    (digit lowWidth 2048 14 frozenTree (min i (34885686-i)) : ℤ) - lowMid
  else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem small_tail : tailSum lowAt 31 59 64674419 = eval% (tailSum lowAt 31 59 64674419) := by
  decide +kernel

end CompactEndpoint

namespace CompactEndpoint
open PackedSubset

theorem tail_branch {get : ℕ → ℤ} {t i n : ℕ} {l r : ℤ}
    (h : ¬ n < i^4) (hl : tailSum get t (i+1) n = l)
    (hr : tailSum get t (i+1) (n-i^4) = r) : tailSum get (t+1) i n = l-r := by
  rw [tailSum, if_neg h, hl, hr]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem endpoint_tail : tailSum lowAt 45 45 64674419 = 0 := by
  have shard3066 : tailSum lowAt 33 57 64674419 = 22843 := by
    decide +kernel

  have shard4323 : tailSum lowAt 33 57 54839923 = -15172 := by
    decide +kernel

  have shard4324 : tailSum lowAt 34 56 64674419 = 38015 := by
    exact tail_branch (t := 33) (i := 56) (n := 64674419) (by decide) shard3066 shard4323

  have shard6187 : tailSum lowAt 34 56 55523794 = 44912 := by
    decide +kernel

  have shard6188 : tailSum lowAt 35 55 64674419 = -6897 := by
    exact tail_branch (t := 34) (i := 55) (n := 64674419) (by decide) shard4324 shard6187

  have shard8961 : tailSum lowAt 35 55 56171363 = -28188 := by
    decide +kernel

  have shard8962 : tailSum lowAt 36 54 64674419 = 21291 := by
    exact tail_branch (t := 35) (i := 54) (n := 64674419) (by decide) shard6188 shard8961

  have shard11895 : tailSum lowAt 35 55 56783938 = 12024 := by
    decide +kernel

  have shard13136 : tailSum lowAt 35 55 48280882 = 2523 := by
    decide +kernel

  have shard13137 : tailSum lowAt 36 54 56783938 = 9501 := by
    exact tail_branch (t := 35) (i := 54) (n := 56783938) (by decide) shard11895 shard13136

  have shard13138 : tailSum lowAt 37 53 64674419 = 11790 := by
    exact tail_branch (t := 36) (i := 53) (n := 64674419) (by decide) shard8962 shard13137

  have shard16259 : tailSum lowAt 35 55 57362803 = 40216 := by
    decide +kernel

  have shard17570 : tailSum lowAt 35 55 48859747 = 20103 := by
    decide +kernel

  have shard17571 : tailSum lowAt 36 54 57362803 = 20113 := by
    exact tail_branch (t := 35) (i := 54) (n := 57362803) (by decide) shard16259 shard17570

  have shard19522 : tailSum lowAt 36 54 49472322 = -116916 := by
    decide +kernel

  have shard19523 : tailSum lowAt 37 53 57362803 = 137029 := by
    exact tail_branch (t := 36) (i := 53) (n := 57362803) (by decide) shard17571 shard19522

  have shard19524 : tailSum lowAt 38 52 64674419 = -125239 := by
    exact tail_branch (t := 37) (i := 52) (n := 64674419) (by decide) shard13138 shard19523

  have shard22797 : tailSum lowAt 35 55 57909218 = -70724 := by
    decide +kernel

  have shard24184 : tailSum lowAt 35 55 49406162 = 12436 := by
    decide +kernel

  have shard24185 : tailSum lowAt 36 54 57909218 = -83160 := by
    exact tail_branch (t := 35) (i := 54) (n := 57909218) (by decide) shard22797 shard24184

  have shard26262 : tailSum lowAt 36 54 50018737 = 175033 := by
    decide +kernel

  have shard26263 : tailSum lowAt 37 53 57909218 = -258193 := by
    exact tail_branch (t := 36) (i := 53) (n := 57909218) (by decide) shard24185 shard26262

  have shard29388 : tailSum lowAt 37 53 50597602 = -214023 := by
    decide +kernel

  have shard29389 : tailSum lowAt 38 52 57909218 = -44170 := by
    exact tail_branch (t := 37) (i := 52) (n := 57909218) (by decide) shard26263 shard29388

  have shard29390 : tailSum lowAt 39 51 64674419 = -81069 := by
    exact tail_branch (t := 38) (i := 51) (n := 64674419) (by decide) shard19524 shard29389

  have shard32831 : tailSum lowAt 35 55 58424419 = 59641 := by
    decide +kernel

  have shard34302 : tailSum lowAt 35 55 49921363 = 31111 := by
    decide +kernel

  have shard34303 : tailSum lowAt 36 54 58424419 = 28530 := by
    exact tail_branch (t := 35) (i := 54) (n := 58424419) (by decide) shard32831 shard34302

  have shard36498 : tailSum lowAt 36 54 50533938 = -77388 := by
    decide +kernel

  have shard36499 : tailSum lowAt 37 53 58424419 = 105918 := by
    exact tail_branch (t := 36) (i := 53) (n := 58424419) (by decide) shard34303 shard36498

  have shard39808 : tailSum lowAt 37 53 51112803 = -16822 := by
    decide +kernel

  have shard39809 : tailSum lowAt 38 52 58424419 = 122740 := by
    exact tail_branch (t := 37) (i := 52) (n := 58424419) (by decide) shard36499 shard39808

  have shard43314 : tailSum lowAt 37 53 51659218 = -152960 := by
    decide +kernel

  have shard44853 : tailSum lowAt 37 53 44347602 = 50264 := by
    decide +kernel

  have shard44854 : tailSum lowAt 38 52 51659218 = -203224 := by
    exact tail_branch (t := 37) (i := 52) (n := 51659218) (by decide) shard43314 shard44853

  have shard44855 : tailSum lowAt 39 51 58424419 = 325964 := by
    exact tail_branch (t := 38) (i := 51) (n := 58424419) (by decide) shard39809 shard44854

  have shard44856 : tailSum lowAt 40 50 64674419 = -407033 := by
    exact tail_branch (t := 39) (i := 50) (n := 64674419) (by decide) shard29390 shard44855

  have shard48473 : tailSum lowAt 35 55 58909618 = 49492 := by
    decide +kernel

  have shard50020 : tailSum lowAt 35 55 50406562 = -73755 := by
    decide +kernel

  have shard50021 : tailSum lowAt 36 54 58909618 = 123247 := by
    exact tail_branch (t := 35) (i := 54) (n := 58909618) (by decide) shard48473 shard50020

  have shard52338 : tailSum lowAt 36 54 51019137 = 41886 := by
    decide +kernel

  have shard52339 : tailSum lowAt 37 53 58909618 = 81361 := by
    exact tail_branch (t := 36) (i := 53) (n := 58909618) (by decide) shard50021 shard52338

  have shard55820 : tailSum lowAt 37 53 51598002 = -133714 := by
    decide +kernel

  have shard55821 : tailSum lowAt 38 52 58909618 = 215075 := by
    exact tail_branch (t := 37) (i := 52) (n := 58909618) (by decide) shard52339 shard55820

  have shard59514 : tailSum lowAt 37 53 52144417 = 554365 := by
    decide +kernel

  have shard61157 : tailSum lowAt 37 53 44832801 = 193625 := by
    decide +kernel

  have shard61158 : tailSum lowAt 38 52 52144417 = 360740 := by
    exact tail_branch (t := 37) (i := 52) (n := 52144417) (by decide) shard59514 shard61157

  have shard61159 : tailSum lowAt 39 51 58909618 = -145665 := by
    exact tail_branch (t := 38) (i := 51) (n := 58909618) (by decide) shard55821 shard61158

  have shard65070 : tailSum lowAt 37 53 52659618 = -35963 := by
    decide +kernel

  have shard66811 : tailSum lowAt 37 53 45348002 = -21466 := by
    decide +kernel

  have shard66812 : tailSum lowAt 38 52 52659618 = -14497 := by
    exact tail_branch (t := 37) (i := 52) (n := 52659618) (by decide) shard65070 shard66811

  have shard69437 : tailSum lowAt 38 52 45894417 = 39840 := by
    decide +kernel

  have shard69438 : tailSum lowAt 39 51 52659618 = -54337 := by
    exact tail_branch (t := 38) (i := 51) (n := 52659618) (by decide) shard66812 shard69437

  have shard69439 : tailSum lowAt 40 50 58909618 = -91328 := by
    exact tail_branch (t := 39) (i := 50) (n := 58909618) (by decide) shard61159 shard69438

  have shard69440 : tailSum lowAt 41 49 64674419 = -315705 := by
    exact tail_branch (t := 40) (i := 49) (n := 64674419) (by decide) shard44856 shard69439

  have shard73199 : tailSum lowAt 35 55 59366003 = -68958 := by
    decide +kernel

  have shard74822 : tailSum lowAt 35 55 50862947 = 33019 := by
    decide +kernel

  have shard74823 : tailSum lowAt 36 54 59366003 = -101977 := by
    exact tail_branch (t := 35) (i := 54) (n := 59366003) (by decide) shard73199 shard74822

  have shard77244 : tailSum lowAt 36 54 51475522 = -3901 := by
    decide +kernel

  have shard77245 : tailSum lowAt 37 53 59366003 = -98076 := by
    exact tail_branch (t := 36) (i := 53) (n := 59366003) (by decide) shard74823 shard77244

  have shard80904 : tailSum lowAt 37 53 52054387 = 66652 := by
    decide +kernel

  have shard80905 : tailSum lowAt 38 52 59366003 = -164728 := by
    exact tail_branch (t := 37) (i := 52) (n := 59366003) (by decide) shard77245 shard80904

  have shard84788 : tailSum lowAt 37 53 52600802 = -10740 := by
    decide +kernel

  have shard86511 : tailSum lowAt 37 53 45289186 = 141063 := by
    decide +kernel

  have shard86512 : tailSum lowAt 38 52 52600802 = -151803 := by
    exact tail_branch (t := 37) (i := 52) (n := 52600802) (by decide) shard84788 shard86511

  have shard86513 : tailSum lowAt 39 51 59366003 = -12925 := by
    exact tail_branch (t := 38) (i := 51) (n := 59366003) (by decide) shard80905 shard86512

  have shard89398 : tailSum lowAt 36 54 53116003 = 69896 := by
    decide +kernel

  have shard90619 : tailSum lowAt 36 54 45225522 = -24389 := by
    decide +kernel

  have shard90620 : tailSum lowAt 37 53 53116003 = 94285 := by
    exact tail_branch (t := 36) (i := 53) (n := 53116003) (by decide) shard89398 shard90619

  have shard92453 : tailSum lowAt 37 53 45804387 = -34820 := by
    decide +kernel

  have shard92454 : tailSum lowAt 38 52 53116003 = 129105 := by
    exact tail_branch (t := 37) (i := 52) (n := 53116003) (by decide) shard90620 shard92453

  have shard95213 : tailSum lowAt 38 52 46350802 = 197457 := by
    decide +kernel

  have shard95214 : tailSum lowAt 39 51 53116003 = -68352 := by
    exact tail_branch (t := 38) (i := 51) (n := 53116003) (by decide) shard92454 shard95213

  have shard95215 : tailSum lowAt 40 50 59366003 = 55427 := by
    exact tail_branch (t := 39) (i := 50) (n := 59366003) (by decide) shard86513 shard95214

  have shard98234 : tailSum lowAt 36 54 53601202 = -60215 := by
    decide +kernel

  have shard99527 : tailSum lowAt 36 54 45710721 = 82678 := by
    decide +kernel

  have shard99528 : tailSum lowAt 37 53 53601202 = -142893 := by
    exact tail_branch (t := 36) (i := 53) (n := 53601202) (by decide) shard98234 shard99527

  have shard101461 : tailSum lowAt 37 53 46289586 = 19549 := by
    decide +kernel

  have shard101462 : tailSum lowAt 38 52 53601202 = -162442 := by
    exact tail_branch (t := 37) (i := 52) (n := 53601202) (by decide) shard99528 shard101461

  have shard104383 : tailSum lowAt 38 52 46836001 = -314141 := by
    decide +kernel

  have shard104384 : tailSum lowAt 39 51 53601202 = 151699 := by
    exact tail_branch (t := 38) (i := 51) (n := 53601202) (by decide) shard101462 shard104383

  have shard107487 : tailSum lowAt 38 52 47351202 = -14355 := by
    decide +kernel

  have shard108864 : tailSum lowAt 38 52 40586001 = -101503 := by
    decide +kernel

  have shard108865 : tailSum lowAt 39 51 47351202 = 87148 := by
    exact tail_branch (t := 38) (i := 51) (n := 47351202) (by decide) shard107487 shard108864

  have shard108866 : tailSum lowAt 40 50 53601202 = 64551 := by
    exact tail_branch (t := 39) (i := 50) (n := 53601202) (by decide) shard104384 shard108865

  have shard108867 : tailSum lowAt 41 49 59366003 = -9124 := by
    exact tail_branch (t := 40) (i := 49) (n := 59366003) (by decide) shard95215 shard108866

  have shard108868 : tailSum lowAt 42 48 64674419 = -306581 := by
    exact tail_branch (t := 41) (i := 48) (n := 64674419) (by decide) shard69440 shard108867

  have shard112797 : tailSum lowAt 35 55 59794738 = 26307 := by
    decide +kernel

  have shard114496 : tailSum lowAt 35 55 51291682 = 92224 := by
    decide +kernel

  have shard114497 : tailSum lowAt 36 54 59794738 = -65917 := by
    exact tail_branch (t := 35) (i := 54) (n := 59794738) (by decide) shard112797 shard114496

  have shard117030 : tailSum lowAt 36 54 51904257 = 258346 := by
    decide +kernel

  have shard117031 : tailSum lowAt 37 53 59794738 = -324263 := by
    exact tail_branch (t := 36) (i := 53) (n := 59794738) (by decide) shard114497 shard117030

  have shard120872 : tailSum lowAt 37 53 52483122 = -249227 := by
    decide +kernel

  have shard120873 : tailSum lowAt 38 52 59794738 = -75036 := by
    exact tail_branch (t := 37) (i := 52) (n := 59794738) (by decide) shard117031 shard120872

  have shard124940 : tailSum lowAt 37 53 53029537 = 247753 := by
    decide +kernel

  have shard126749 : tailSum lowAt 37 53 45717921 = 1173 := by
    decide +kernel

  have shard126750 : tailSum lowAt 38 52 53029537 = 246580 := by
    exact tail_branch (t := 37) (i := 52) (n := 53029537) (by decide) shard124940 shard126749

  have shard126751 : tailSum lowAt 39 51 59794738 = -321616 := by
    exact tail_branch (t := 38) (i := 51) (n := 59794738) (by decide) shard120873 shard126750

  have shard129752 : tailSum lowAt 36 54 53544738 = -155669 := by
    decide +kernel

  have shard131035 : tailSum lowAt 36 54 45654257 = 33775 := by
    decide +kernel

  have shard131036 : tailSum lowAt 37 53 53544738 = -189444 := by
    exact tail_branch (t := 36) (i := 53) (n := 53544738) (by decide) shard129752 shard131035

  have shard132959 : tailSum lowAt 37 53 46233122 = 113515 := by
    decide +kernel

  have shard132960 : tailSum lowAt 38 52 53544738 = -302959 := by
    exact tail_branch (t := 37) (i := 52) (n := 53544738) (by decide) shard131036 shard132959

  have shard135871 : tailSum lowAt 38 52 46779537 = -18233 := by
    decide +kernel

  have shard135872 : tailSum lowAt 39 51 53544738 = -284726 := by
    exact tail_branch (t := 38) (i := 51) (n := 53544738) (by decide) shard132960 shard135871

  have shard135873 : tailSum lowAt 40 50 59794738 = -36890 := by
    exact tail_branch (t := 39) (i := 50) (n := 59794738) (by decide) shard126751 shard135872

  have shard139038 : tailSum lowAt 36 54 54029937 = 291442 := by
    decide +kernel

  have shard140401 : tailSum lowAt 36 54 46139456 = -203030 := by
    decide +kernel

  have shard140402 : tailSum lowAt 37 53 54029937 = 494472 := by
    exact tail_branch (t := 36) (i := 53) (n := 54029937) (by decide) shard139038 shard140401

  have shard142435 : tailSum lowAt 37 53 46718321 = 246358 := by
    decide +kernel

  have shard142436 : tailSum lowAt 38 52 54029937 = 248114 := by
    exact tail_branch (t := 37) (i := 52) (n := 54029937) (by decide) shard140402 shard142435

  have shard145505 : tailSum lowAt 38 52 47264736 = -278130 := by
    decide +kernel

  have shard145506 : tailSum lowAt 39 51 54029937 = 526244 := by
    exact tail_branch (t := 38) (i := 51) (n := 54029937) (by decide) shard142436 shard145505

  have shard148777 : tailSum lowAt 38 52 47779937 = 92893 := by
    decide +kernel

  have shard150224 : tailSum lowAt 38 52 41014736 = -53057 := by
    decide +kernel

  have shard150225 : tailSum lowAt 39 51 47779937 = 145950 := by
    exact tail_branch (t := 38) (i := 51) (n := 47779937) (by decide) shard148777 shard150224

  have shard150226 : tailSum lowAt 40 50 54029937 = 380294 := by
    exact tail_branch (t := 39) (i := 50) (n := 54029937) (by decide) shard145506 shard150225

  have shard150227 : tailSum lowAt 41 49 59794738 = -417184 := by
    exact tail_branch (t := 40) (i := 49) (n := 59794738) (by decide) shard135873 shard150226

  have shard153536 : tailSum lowAt 36 54 54486322 = 225088 := by
    decide +kernel

  have shard154965 : tailSum lowAt 36 54 46595841 = -115969 := by
    decide +kernel

  have shard154966 : tailSum lowAt 37 53 54486322 = 341057 := by
    exact tail_branch (t := 36) (i := 53) (n := 54486322) (by decide) shard153536 shard154965

  have shard157103 : tailSum lowAt 37 53 47174706 = -36748 := by
    decide +kernel

  have shard157104 : tailSum lowAt 38 52 54486322 = 377805 := by
    exact tail_branch (t := 37) (i := 52) (n := 54486322) (by decide) shard154966 shard157103

  have shard160351 : tailSum lowAt 38 52 47721121 = 199313 := by
    decide +kernel

  have shard160352 : tailSum lowAt 39 51 54486322 = 178492 := by
    exact tail_branch (t := 38) (i := 51) (n := 54486322) (by decide) shard157104 shard160351

  have shard163783 : tailSum lowAt 38 52 48236322 = -35649 := by
    decide +kernel

  have shard165316 : tailSum lowAt 38 52 41471121 = -149590 := by
    decide +kernel

  have shard165317 : tailSum lowAt 39 51 48236322 = 113941 := by
    exact tail_branch (t := 38) (i := 51) (n := 48236322) (by decide) shard163783 shard165316

  have shard165318 : tailSum lowAt 40 50 54486322 = 64551 := by
    exact tail_branch (t := 39) (i := 50) (n := 54486322) (by decide) shard160352 shard165317

  have shard168947 : tailSum lowAt 38 52 48721521 = -308351 := by
    decide +kernel

  have shard170580 : tailSum lowAt 38 52 41956320 = 80297 := by
    decide +kernel

  have shard170581 : tailSum lowAt 39 51 48721521 = -388648 := by
    exact tail_branch (t := 38) (i := 51) (n := 48721521) (by decide) shard168947 shard170580

  have shard173038 : tailSum lowAt 39 51 42471521 = 20987 := by
    decide +kernel

  have shard173039 : tailSum lowAt 40 50 48721521 = -409635 := by
    exact tail_branch (t := 39) (i := 50) (n := 48721521) (by decide) shard170581 shard173038

  have shard173040 : tailSum lowAt 41 49 54486322 = 474186 := by
    exact tail_branch (t := 40) (i := 49) (n := 54486322) (by decide) shard165318 shard173039

  have shard173041 : tailSum lowAt 42 48 59794738 = -891370 := by
    exact tail_branch (t := 41) (i := 48) (n := 59794738) (by decide) shard150227 shard173040

  have shard173042 : tailSum lowAt 43 47 64674419 = 584789 := by
    exact tail_branch (t := 42) (i := 47) (n := 64674419) (by decide) shard108868 shard173041

  have shard177115 : tailSum lowAt 35 55 60196963 = -83974 := by
    decide +kernel

  have shard178878 : tailSum lowAt 35 55 51693907 = 34421 := by
    decide +kernel

  have shard178879 : tailSum lowAt 36 54 60196963 = -118395 := by
    exact tail_branch (t := 35) (i := 54) (n := 60196963) (by decide) shard177115 shard178878

  have shard181522 : tailSum lowAt 36 54 52306482 = -174 := by
    decide +kernel

  have shard181523 : tailSum lowAt 37 53 60196963 = -118221 := by
    exact tail_branch (t := 36) (i := 53) (n := 60196963) (by decide) shard178879 shard181522

  have shard185524 : tailSum lowAt 37 53 52885347 = 74658 := by
    decide +kernel

  have shard185525 : tailSum lowAt 38 52 60196963 = -192879 := by
    exact tail_branch (t := 37) (i := 52) (n := 60196963) (by decide) shard181523 shard185524

  have shard188492 : tailSum lowAt 36 54 53431762 = -77482 := by
    decide +kernel

  have shard189763 : tailSum lowAt 36 54 45541281 = -69572 := by
    decide +kernel

  have shard189764 : tailSum lowAt 37 53 53431762 = -7910 := by
    exact tail_branch (t := 36) (i := 53) (n := 53431762) (by decide) shard188492 shard189763

  have shard191665 : tailSum lowAt 37 53 46120146 = 154375 := by
    decide +kernel

  have shard191666 : tailSum lowAt 38 52 53431762 = -162285 := by
    exact tail_branch (t := 37) (i := 52) (n := 53431762) (by decide) shard189764 shard191665

  have shard191667 : tailSum lowAt 39 51 60196963 = -30594 := by
    exact tail_branch (t := 38) (i := 51) (n := 60196963) (by decide) shard185525 shard191666

  have shard194802 : tailSum lowAt 36 54 53946963 = 87360 := by
    decide +kernel

  have shard196151 : tailSum lowAt 36 54 46056482 = -23168 := by
    decide +kernel

  have shard196152 : tailSum lowAt 37 53 53946963 = 110528 := by
    exact tail_branch (t := 36) (i := 53) (n := 53946963) (by decide) shard194802 shard196151

  have shard198159 : tailSum lowAt 37 53 46635347 = -41375 := by
    decide +kernel

  have shard198160 : tailSum lowAt 38 52 53946963 = 151903 := by
    exact tail_branch (t := 37) (i := 52) (n := 53946963) (by decide) shard196152 shard198159

  have shard201207 : tailSum lowAt 38 52 47181762 = 216047 := by
    decide +kernel

  have shard201208 : tailSum lowAt 39 51 53946963 = -64144 := by
    exact tail_branch (t := 38) (i := 51) (n := 53946963) (by decide) shard198160 shard201207

  have shard201209 : tailSum lowAt 40 50 60196963 = 33550 := by
    exact tail_branch (t := 39) (i := 50) (n := 60196963) (by decide) shard191667 shard201208

  have shard204504 : tailSum lowAt 36 54 54432162 = -67589 := by
    decide +kernel

  have shard205921 : tailSum lowAt 36 54 46541681 = 98490 := by
    decide +kernel

  have shard205922 : tailSum lowAt 37 53 54432162 = -166079 := by
    exact tail_branch (t := 36) (i := 53) (n := 54432162) (by decide) shard204504 shard205921

  have shard208049 : tailSum lowAt 37 53 47120546 = 21127 := by
    decide +kernel

  have shard208050 : tailSum lowAt 38 52 54432162 = -187206 := by
    exact tail_branch (t := 37) (i := 52) (n := 54432162) (by decide) shard205922 shard208049

  have shard211269 : tailSum lowAt 38 52 47666961 = -303759 := by
    decide +kernel

  have shard211270 : tailSum lowAt 39 51 54432162 = 116553 := by
    exact tail_branch (t := 38) (i := 51) (n := 54432162) (by decide) shard208050 shard211269

  have shard214681 : tailSum lowAt 38 52 48182162 = -3818 := by
    decide +kernel

  have shard216206 : tailSum lowAt 38 52 41416961 = -127637 := by
    decide +kernel

  have shard216207 : tailSum lowAt 39 51 48182162 = 123819 := by
    exact tail_branch (t := 38) (i := 51) (n := 48182162) (by decide) shard214681 shard216206

  have shard216208 : tailSum lowAt 40 50 54432162 = -7266 := by
    exact tail_branch (t := 39) (i := 50) (n := 54432162) (by decide) shard211270 shard216207

  have shard216209 : tailSum lowAt 41 49 60196963 = 40816 := by
    exact tail_branch (t := 40) (i := 49) (n := 60196963) (by decide) shard201209 shard216208

  have shard219654 : tailSum lowAt 36 54 54888547 = 129459 := by
    decide +kernel

  have shard221149 : tailSum lowAt 36 54 46998066 = -9954 := by
    decide +kernel

  have shard221150 : tailSum lowAt 37 53 54888547 = 139413 := by
    exact tail_branch (t := 36) (i := 53) (n := 54888547) (by decide) shard219654 shard221149

  have shard223393 : tailSum lowAt 37 53 47576931 = -84025 := by
    decide +kernel

  have shard223394 : tailSum lowAt 38 52 54888547 = 223438 := by
    exact tail_branch (t := 37) (i := 52) (n := 54888547) (by decide) shard221150 shard223393

  have shard226785 : tailSum lowAt 38 52 48123346 = 120983 := by
    decide +kernel

  have shard226786 : tailSum lowAt 39 51 54888547 = 102455 := by
    exact tail_branch (t := 38) (i := 51) (n := 54888547) (by decide) shard223394 shard226785

  have shard230385 : tailSum lowAt 38 52 48638547 = -137127 := by
    decide +kernel

  have shard232000 : tailSum lowAt 38 52 41873346 = -99402 := by
    decide +kernel

  have shard232001 : tailSum lowAt 39 51 48638547 = -37725 := by
    exact tail_branch (t := 38) (i := 51) (n := 48638547) (by decide) shard230385 shard232000

  have shard232002 : tailSum lowAt 40 50 54888547 = 140180 := by
    exact tail_branch (t := 39) (i := 50) (n := 54888547) (by decide) shard226786 shard232001

  have shard235819 : tailSum lowAt 38 52 49123746 = 11578 := by
    decide +kernel

  have shard237528 : tailSum lowAt 38 52 42358545 = 80802 := by
    decide +kernel

  have shard237529 : tailSum lowAt 39 51 49123746 = -69224 := by
    exact tail_branch (t := 38) (i := 51) (n := 49123746) (by decide) shard235819 shard237528

  have shard240116 : tailSum lowAt 39 51 42873746 = 17506 := by
    decide +kernel

  have shard240117 : tailSum lowAt 40 50 49123746 = -86730 := by
    exact tail_branch (t := 39) (i := 50) (n := 49123746) (by decide) shard237529 shard240116

  have shard240118 : tailSum lowAt 41 49 54888547 = 226910 := by
    exact tail_branch (t := 40) (i := 49) (n := 54888547) (by decide) shard232002 shard240117

  have shard240119 : tailSum lowAt 42 48 60196963 = -186094 := by
    exact tail_branch (t := 41) (i := 48) (n := 60196963) (by decide) shard216209 shard240118

  have shard243728 : tailSum lowAt 36 54 55317282 = 230191 := by
    decide +kernel

  have shard245295 : tailSum lowAt 36 54 47426801 = -124860 := by
    decide +kernel

  have shard245296 : tailSum lowAt 37 53 55317282 = 355051 := by
    exact tail_branch (t := 36) (i := 53) (n := 55317282) (by decide) shard243728 shard245295

  have shard247639 : tailSum lowAt 37 53 48005666 = -31564 := by
    decide +kernel

  have shard247640 : tailSum lowAt 38 52 55317282 = 386615 := by
    exact tail_branch (t := 37) (i := 52) (n := 55317282) (by decide) shard245296 shard247639

  have shard251201 : tailSum lowAt 38 52 48552081 = 254682 := by
    decide +kernel

  have shard251202 : tailSum lowAt 39 51 55317282 = 131933 := by
    exact tail_branch (t := 38) (i := 51) (n := 55317282) (by decide) shard247640 shard251201

  have shard254991 : tailSum lowAt 38 52 49067282 = -35847 := by
    decide +kernel

  have shard256692 : tailSum lowAt 38 52 42302081 = -175953 := by
    decide +kernel

  have shard256693 : tailSum lowAt 39 51 49067282 = 140106 := by
    exact tail_branch (t := 38) (i := 51) (n := 49067282) (by decide) shard254991 shard256692

  have shard256694 : tailSum lowAt 40 50 55317282 = -8173 := by
    exact tail_branch (t := 39) (i := 50) (n := 55317282) (by decide) shard251202 shard256693

  have shard260683 : tailSum lowAt 38 52 49552481 = -344516 := by
    decide +kernel

  have shard262486 : tailSum lowAt 38 52 42787280 = 106611 := by
    decide +kernel

  have shard262487 : tailSum lowAt 39 51 49552481 = -451127 := by
    exact tail_branch (t := 38) (i := 51) (n := 49552481) (by decide) shard260683 shard262486

  have shard265228 : tailSum lowAt 39 51 43302481 = 8493 := by
    decide +kernel

  have shard265229 : tailSum lowAt 40 50 49552481 = -459620 := by
    exact tail_branch (t := 39) (i := 50) (n := 49552481) (by decide) shard262487 shard265228

  have shard265230 : tailSum lowAt 41 49 55317282 = 451447 := by
    exact tail_branch (t := 40) (i := 49) (n := 55317282) (by decide) shard256694 shard265229

  have shard268169 : tailSum lowAt 37 53 50008866 = -171154 := by
    decide +kernel

  have shard269438 : tailSum lowAt 37 53 42697250 = 90921 := by
    decide +kernel

  have shard269439 : tailSum lowAt 38 52 50008866 = -262075 := by
    exact tail_branch (t := 37) (i := 52) (n := 50008866) (by decide) shard268169 shard269438

  have shard271350 : tailSum lowAt 38 52 43243665 = -322099 := by
    decide +kernel

  have shard271351 : tailSum lowAt 39 51 50008866 = 60024 := by
    exact tail_branch (t := 38) (i := 51) (n := 50008866) (by decide) shard269439 shard271350

  have shard274244 : tailSum lowAt 39 51 43758866 = 31986 := by
    decide +kernel

  have shard274245 : tailSum lowAt 40 50 50008866 = 28038 := by
    exact tail_branch (t := 39) (i := 50) (n := 50008866) (by decide) shard271351 shard274244

  have shard277320 : tailSum lowAt 39 51 44244065 = 184592 := by
    decide +kernel

  have shard278699 : tailSum lowAt 39 51 37994065 = -45903 := by
    decide +kernel

  have shard278700 : tailSum lowAt 40 50 44244065 = 230495 := by
    exact tail_branch (t := 39) (i := 50) (n := 44244065) (by decide) shard277320 shard278699

  have shard278701 : tailSum lowAt 41 49 50008866 = -202457 := by
    exact tail_branch (t := 40) (i := 49) (n := 50008866) (by decide) shard274245 shard278700

  have shard278702 : tailSum lowAt 42 48 55317282 = 653904 := by
    exact tail_branch (t := 41) (i := 48) (n := 55317282) (by decide) shard265230 shard278701

  have shard278703 : tailSum lowAt 43 47 60196963 = -839998 := by
    exact tail_branch (t := 42) (i := 47) (n := 60196963) (by decide) shard240119 shard278702

  have shard278704 : tailSum lowAt 44 46 64674419 = 1424787 := by
    exact tail_branch (t := 43) (i := 46) (n := 64674419) (by decide) shard173042 shard278703

  have shard281697 : tailSum lowAt 34 56 60573794 = -190086 := by
    decide +kernel

  have shard282938 : tailSum lowAt 34 56 51423169 = -40477 := by
    decide +kernel

  have shard282939 : tailSum lowAt 35 55 60573794 = -149609 := by
    exact tail_branch (t := 34) (i := 55) (n := 60573794) (by decide) shard281697 shard282938

  have shard284772 : tailSum lowAt 35 55 52070738 = 6823 := by
    decide +kernel

  have shard284773 : tailSum lowAt 36 54 60573794 = -156432 := by
    exact tail_branch (t := 35) (i := 54) (n := 60573794) (by decide) shard282939 shard284772

  have shard287528 : tailSum lowAt 36 54 52683313 = 54864 := by
    decide +kernel

  have shard287529 : tailSum lowAt 37 53 60573794 = -211296 := by
    exact tail_branch (t := 36) (i := 53) (n := 60573794) (by decide) shard284773 shard287528

  have shard290448 : tailSum lowAt 36 54 53262178 = -109246 := by
    decide +kernel

  have shard291691 : tailSum lowAt 36 54 45371697 = 55797 := by
    decide +kernel

  have shard291692 : tailSum lowAt 37 53 53262178 = -165043 := by
    exact tail_branch (t := 36) (i := 53) (n := 53262178) (by decide) shard290448 shard291691

  have shard291693 : tailSum lowAt 38 52 60573794 = -46253 := by
    exact tail_branch (t := 37) (i := 52) (n := 60573794) (by decide) shard287529 shard291692

  have shard294786 : tailSum lowAt 36 54 53808593 = -110340 := by
    decide +kernel

  have shard296113 : tailSum lowAt 36 54 45918112 = 114596 := by
    decide +kernel

  have shard296114 : tailSum lowAt 37 53 53808593 = -224936 := by
    exact tail_branch (t := 36) (i := 53) (n := 53808593) (by decide) shard294786 shard296113

  have shard298095 : tailSum lowAt 37 53 46496977 = -19773 := by
    decide +kernel

  have shard298096 : tailSum lowAt 38 52 53808593 = -205163 := by
    exact tail_branch (t := 37) (i := 52) (n := 53808593) (by decide) shard296114 shard298095

  have shard298097 : tailSum lowAt 39 51 60573794 = 158910 := by
    exact tail_branch (t := 38) (i := 51) (n := 60573794) (by decide) shard291693 shard298096

  have shard301354 : tailSum lowAt 36 54 54323794 = -58563 := by
    decide +kernel

  have shard302755 : tailSum lowAt 36 54 46433313 = 128152 := by
    decide +kernel

  have shard302756 : tailSum lowAt 37 53 54323794 = -186715 := by
    exact tail_branch (t := 36) (i := 53) (n := 54323794) (by decide) shard301354 shard302755

  have shard304855 : tailSum lowAt 37 53 47012178 = 106081 := by
    decide +kernel

  have shard304856 : tailSum lowAt 38 52 54323794 = -292796 := by
    exact tail_branch (t := 37) (i := 52) (n := 54323794) (by decide) shard302756 shard304855

  have shard308035 : tailSum lowAt 38 52 47558593 = 42417 := by
    decide +kernel

  have shard308036 : tailSum lowAt 39 51 54323794 = -335213 := by
    exact tail_branch (t := 38) (i := 51) (n := 54323794) (by decide) shard304856 shard308035

  have shard308037 : tailSum lowAt 40 50 60573794 = 494123 := by
    exact tail_branch (t := 39) (i := 50) (n := 60573794) (by decide) shard298097 shard308036

  have shard311460 : tailSum lowAt 36 54 54808993 = 29515 := by
    decide +kernel

  have shard312941 : tailSum lowAt 36 54 46918512 = -69140 := by
    decide +kernel

  have shard312942 : tailSum lowAt 37 53 54808993 = 98655 := by
    exact tail_branch (t := 36) (i := 53) (n := 54808993) (by decide) shard311460 shard312941

  have shard315171 : tailSum lowAt 37 53 47497377 = 12486 := by
    decide +kernel

  have shard315172 : tailSum lowAt 38 52 54808993 = 86169 := by
    exact tail_branch (t := 37) (i := 52) (n := 54808993) (by decide) shard312942 shard315171

  have shard318527 : tailSum lowAt 38 52 48043792 = 431000 := by
    decide +kernel

  have shard318528 : tailSum lowAt 39 51 54808993 = -344831 := by
    exact tail_branch (t := 38) (i := 51) (n := 54808993) (by decide) shard315172 shard318527

  have shard322093 : tailSum lowAt 38 52 48558993 = -63043 := by
    decide +kernel

  have shard323690 : tailSum lowAt 38 52 41793792 = -188790 := by
    decide +kernel

  have shard323691 : tailSum lowAt 39 51 48558993 = 125747 := by
    exact tail_branch (t := 38) (i := 51) (n := 48558993) (by decide) shard322093 shard323690

  have shard323692 : tailSum lowAt 40 50 54808993 = -470578 := by
    exact tail_branch (t := 39) (i := 50) (n := 54808993) (by decide) shard318528 shard323691

  have shard323693 : tailSum lowAt 41 49 60573794 = 964701 := by
    exact tail_branch (t := 40) (i := 49) (n := 60573794) (by decide) shard308037 shard323692

  have shard327278 : tailSum lowAt 36 54 55265378 = 224536 := by
    decide +kernel

  have shard328833 : tailSum lowAt 36 54 47374897 = -19878 := by
    decide +kernel

  have shard328834 : tailSum lowAt 37 53 55265378 = 244414 := by
    exact tail_branch (t := 36) (i := 53) (n := 55265378) (by decide) shard327278 shard328833

  have shard331171 : tailSum lowAt 37 53 47953762 = 38664 := by
    decide +kernel

  have shard331172 : tailSum lowAt 38 52 55265378 = 205750 := by
    exact tail_branch (t := 37) (i := 52) (n := 55265378) (by decide) shard328834 shard331171

  have shard334721 : tailSum lowAt 38 52 48500177 = -5060 := by
    decide +kernel

  have shard334722 : tailSum lowAt 39 51 55265378 = 210810 := by
    exact tail_branch (t := 38) (i := 51) (n := 55265378) (by decide) shard331172 shard334721

  have shard338481 : tailSum lowAt 38 52 49015378 = 10220 := by
    decide +kernel

  have shard340172 : tailSum lowAt 38 52 42250177 = -49551 := by
    decide +kernel

  have shard340173 : tailSum lowAt 39 51 49015378 = 59771 := by
    exact tail_branch (t := 38) (i := 51) (n := 49015378) (by decide) shard338481 shard340172

  have shard340174 : tailSum lowAt 40 50 55265378 = 151039 := by
    exact tail_branch (t := 39) (i := 50) (n := 55265378) (by decide) shard334722 shard340173

  have shard344131 : tailSum lowAt 38 52 49500577 = -83044 := by
    decide +kernel

  have shard345926 : tailSum lowAt 38 52 42735376 = 152334 := by
    decide +kernel

  have shard345927 : tailSum lowAt 39 51 49500577 = -235378 := by
    exact tail_branch (t := 38) (i := 51) (n := 49500577) (by decide) shard344131 shard345926

  have shard348642 : tailSum lowAt 39 51 43250577 = -10745 := by
    decide +kernel

  have shard348643 : tailSum lowAt 40 50 49500577 = -224633 := by
    exact tail_branch (t := 39) (i := 50) (n := 49500577) (by decide) shard345927 shard348642

  have shard348644 : tailSum lowAt 41 49 55265378 = 375672 := by
    exact tail_branch (t := 40) (i := 49) (n := 55265378) (by decide) shard340174 shard348643

  have shard348645 : tailSum lowAt 42 48 60573794 = 589029 := by
    exact tail_branch (t := 41) (i := 48) (n := 60573794) (by decide) shard323693 shard348644

  have shard352376 : tailSum lowAt 36 54 55694113 = -347168 := by
    decide +kernel

  have shard354013 : tailSum lowAt 36 54 47803632 = 38541 := by
    decide +kernel

  have shard354014 : tailSum lowAt 37 53 55694113 = -385709 := by
    exact tail_branch (t := 36) (i := 53) (n := 55694113) (by decide) shard352376 shard354013

  have shard356471 : tailSum lowAt 37 53 48382497 = 378210 := by
    decide +kernel

  have shard356472 : tailSum lowAt 38 52 55694113 = -763919 := by
    exact tail_branch (t := 37) (i := 52) (n := 55694113) (by decide) shard354014 shard356471

  have shard360181 : tailSum lowAt 38 52 48928912 = -272217 := by
    decide +kernel

  have shard360182 : tailSum lowAt 39 51 55694113 = -491702 := by
    exact tail_branch (t := 38) (i := 51) (n := 55694113) (by decide) shard356472 shard360181

  have shard364125 : tailSum lowAt 38 52 49444113 = 717886 := by
    decide +kernel

  have shard365906 : tailSum lowAt 38 52 42678912 = 107328 := by
    decide +kernel

  have shard365907 : tailSum lowAt 39 51 49444113 = 610558 := by
    exact tail_branch (t := 38) (i := 51) (n := 49444113) (by decide) shard364125 shard365906

  have shard365908 : tailSum lowAt 40 50 55694113 = -1102260 := by
    exact tail_branch (t := 39) (i := 50) (n := 55694113) (by decide) shard360182 shard365907

  have shard368817 : tailSum lowAt 37 53 49929312 = -164547 := by
    decide +kernel

  have shard370072 : tailSum lowAt 37 53 42617696 = -362050 := by
    decide +kernel

  have shard370073 : tailSum lowAt 38 52 49929312 = 197503 := by
    exact tail_branch (t := 37) (i := 52) (n := 49929312) (by decide) shard368817 shard370072

  have shard371966 : tailSum lowAt 38 52 43164111 = 92813 := by
    decide +kernel

  have shard371967 : tailSum lowAt 39 51 49929312 = 104690 := by
    exact tail_branch (t := 38) (i := 51) (n := 49929312) (by decide) shard370073 shard371966

  have shard374836 : tailSum lowAt 39 51 43679312 = -552334 := by
    decide +kernel

  have shard374837 : tailSum lowAt 40 50 49929312 = 657024 := by
    exact tail_branch (t := 39) (i := 50) (n := 49929312) (by decide) shard371967 shard374836

  have shard374838 : tailSum lowAt 41 49 55694113 = -1759284 := by
    exact tail_branch (t := 40) (i := 49) (n := 55694113) (by decide) shard365908 shard374837

  have shard377899 : tailSum lowAt 37 53 50385697 = -45326 := by
    decide +kernel

  have shard379230 : tailSum lowAt 37 53 43074081 = 24044 := by
    decide +kernel

  have shard379231 : tailSum lowAt 38 52 50385697 = -69370 := by
    exact tail_branch (t := 37) (i := 52) (n := 50385697) (by decide) shard377899 shard379230

  have shard381226 : tailSum lowAt 38 52 43620496 = -114284 := by
    decide +kernel

  have shard381227 : tailSum lowAt 39 51 50385697 = 44914 := by
    exact tail_branch (t := 38) (i := 51) (n := 50385697) (by decide) shard379231 shard381226

  have shard384258 : tailSum lowAt 39 51 44135697 = -104958 := by
    decide +kernel

  have shard384259 : tailSum lowAt 40 50 50385697 = 149872 := by
    exact tail_branch (t := 39) (i := 50) (n := 50385697) (by decide) shard381227 shard384258

  have shard387474 : tailSum lowAt 39 51 44620896 = 41207 := by
    decide +kernel

  have shard388921 : tailSum lowAt 39 51 38370896 = 140285 := by
    decide +kernel

  have shard388922 : tailSum lowAt 40 50 44620896 = -99078 := by
    exact tail_branch (t := 39) (i := 50) (n := 44620896) (by decide) shard387474 shard388921

  have shard388923 : tailSum lowAt 41 49 50385697 = 248950 := by
    exact tail_branch (t := 40) (i := 49) (n := 50385697) (by decide) shard384259 shard388922

  have shard388924 : tailSum lowAt 42 48 55694113 = -2008234 := by
    exact tail_branch (t := 41) (i := 48) (n := 55694113) (by decide) shard374838 shard388923

  have shard388925 : tailSum lowAt 43 47 60573794 = 2597263 := by
    exact tail_branch (t := 42) (i := 47) (n := 60573794) (by decide) shard348645 shard388924

  have shard392836 : tailSum lowAt 36 54 56096338 = 238639 := by
    decide +kernel

  have shard394541 : tailSum lowAt 36 54 48205857 = -32563 := by
    decide +kernel

  have shard394542 : tailSum lowAt 37 53 56096338 = 271202 := by
    exact tail_branch (t := 36) (i := 53) (n := 56096338) (by decide) shard392836 shard394541

  have shard397103 : tailSum lowAt 37 53 48784722 = 33472 := by
    decide +kernel

  have shard397104 : tailSum lowAt 38 52 56096338 = 237730 := by
    exact tail_branch (t := 37) (i := 52) (n := 56096338) (by decide) shard394542 shard397103

  have shard400999 : tailSum lowAt 38 52 49331137 = -12685 := by
    decide +kernel

  have shard401000 : tailSum lowAt 39 51 56096338 = 250415 := by
    exact tail_branch (t := 38) (i := 51) (n := 56096338) (by decide) shard397104 shard400999

  have shard403887 : tailSum lowAt 37 53 49846338 = -53412 := by
    decide +kernel

  have shard405138 : tailSum lowAt 37 53 42534722 = -48771 := by
    decide +kernel

  have shard405139 : tailSum lowAt 38 52 49846338 = -4641 := by
    exact tail_branch (t := 37) (i := 52) (n := 49846338) (by decide) shard403887 shard405138

  have shard407012 : tailSum lowAt 38 52 43081137 = -51860 := by
    decide +kernel

  have shard407013 : tailSum lowAt 39 51 49846338 = 47219 := by
    exact tail_branch (t := 38) (i := 51) (n := 49846338) (by decide) shard405139 shard407012

  have shard407014 : tailSum lowAt 40 50 56096338 = 203196 := by
    exact tail_branch (t := 39) (i := 50) (n := 56096338) (by decide) shard401000 shard407013

  have shard410049 : tailSum lowAt 37 53 50331537 = -90043 := by
    decide +kernel

  have shard411368 : tailSum lowAt 37 53 43019921 = -10017 := by
    decide +kernel

  have shard411369 : tailSum lowAt 38 52 50331537 = -80026 := by
    exact tail_branch (t := 37) (i := 52) (n := 50331537) (by decide) shard410049 shard411368

  have shard413350 : tailSum lowAt 38 52 43566336 = 173813 := by
    decide +kernel

  have shard413351 : tailSum lowAt 39 51 50331537 = -253839 := by
    exact tail_branch (t := 38) (i := 51) (n := 50331537) (by decide) shard411369 shard413350

  have shard416370 : tailSum lowAt 39 51 44081537 = -28513 := by
    decide +kernel

  have shard416371 : tailSum lowAt 40 50 50331537 = -225326 := by
    exact tail_branch (t := 39) (i := 50) (n := 50331537) (by decide) shard413351 shard416370

  have shard416372 : tailSum lowAt 41 49 56096338 = 428522 := by
    exact tail_branch (t := 40) (i := 49) (n := 56096338) (by decide) shard407014 shard416371

  have shard419563 : tailSum lowAt 37 53 50787922 = -228341 := by
    decide +kernel

  have shard420958 : tailSum lowAt 37 53 43476306 = 58404 := by
    decide +kernel

  have shard420959 : tailSum lowAt 38 52 50787922 = -286745 := by
    exact tail_branch (t := 37) (i := 52) (n := 50787922) (by decide) shard419563 shard420958

  have shard423052 : tailSum lowAt 38 52 44022721 = -31696 := by
    decide +kernel

  have shard423053 : tailSum lowAt 39 51 50787922 = -255049 := by
    exact tail_branch (t := 38) (i := 51) (n := 50787922) (by decide) shard420959 shard423052

  have shard426234 : tailSum lowAt 39 51 44537922 = 85396 := by
    decide +kernel

  have shard426235 : tailSum lowAt 40 50 50787922 = -340445 := by
    exact tail_branch (t := 39) (i := 50) (n := 50787922) (by decide) shard423053 shard426234

  have shard429620 : tailSum lowAt 39 51 45023121 = 251450 := by
    decide +kernel

  have shard431149 : tailSum lowAt 39 51 38773121 = -56852 := by
    decide +kernel

  have shard431150 : tailSum lowAt 40 50 45023121 = 308302 := by
    exact tail_branch (t := 39) (i := 50) (n := 45023121) (by decide) shard429620 shard431149

  have shard431151 : tailSum lowAt 41 49 50787922 = -648747 := by
    exact tail_branch (t := 40) (i := 49) (n := 50787922) (by decide) shard426235 shard431150

  have shard431152 : tailSum lowAt 42 48 56096338 = 1077269 := by
    exact tail_branch (t := 41) (i := 48) (n := 56096338) (by decide) shard416372 shard431151

  have shard434501 : tailSum lowAt 37 53 51216657 = -50183 := by
    decide +kernel

  have shard435970 : tailSum lowAt 37 53 43905041 = 25523 := by
    decide +kernel

  have shard435971 : tailSum lowAt 38 52 51216657 = -75706 := by
    exact tail_branch (t := 37) (i := 52) (n := 51216657) (by decide) shard434501 shard435970

  have shard438176 : tailSum lowAt 38 52 44451456 = -100881 := by
    decide +kernel

  have shard438177 : tailSum lowAt 39 51 51216657 = 25175 := by
    exact tail_branch (t := 38) (i := 51) (n := 51216657) (by decide) shard435971 shard438176

  have shard441538 : tailSum lowAt 39 51 44966657 = -105136 := by
    decide +kernel

  have shard441539 : tailSum lowAt 40 50 51216657 = 130311 := by
    exact tail_branch (t := 39) (i := 50) (n := 51216657) (by decide) shard438177 shard441538

  have shard445096 : tailSum lowAt 39 51 45451856 = 21824 := by
    decide +kernel

  have shard446715 : tailSum lowAt 39 51 39201856 = 146572 := by
    decide +kernel

  have shard446716 : tailSum lowAt 40 50 45451856 = -124748 := by
    exact tail_branch (t := 39) (i := 50) (n := 45451856) (by decide) shard445096 shard446715

  have shard446717 : tailSum lowAt 41 49 51216657 = 255059 := by
    exact tail_branch (t := 40) (i := 49) (n := 51216657) (by decide) shard441539 shard446716

  have shard450492 : tailSum lowAt 39 51 45908241 = 63589 := by
    decide +kernel

  have shard452209 : tailSum lowAt 39 51 39658241 = -73419 := by
    decide +kernel

  have shard452210 : tailSum lowAt 40 50 45908241 = 137008 := by
    exact tail_branch (t := 39) (i := 50) (n := 45908241) (by decide) shard450492 shard452209

  have shard454823 : tailSum lowAt 40 50 40143440 = -213258 := by
    decide +kernel

  have shard454824 : tailSum lowAt 41 49 45908241 = 350266 := by
    exact tail_branch (t := 40) (i := 49) (n := 45908241) (by decide) shard452210 shard454823

  have shard454825 : tailSum lowAt 42 48 51216657 = -95207 := by
    exact tail_branch (t := 41) (i := 48) (n := 51216657) (by decide) shard446717 shard454824

  have shard454826 : tailSum lowAt 43 47 56096338 = 1172476 := by
    exact tail_branch (t := 42) (i := 47) (n := 56096338) (by decide) shard431152 shard454825

  have shard454827 : tailSum lowAt 44 46 60573794 = 1424787 := by
    exact tail_branch (t := 43) (i := 46) (n := 60573794) (by decide) shard388925 shard454826

  have shard454828 : tailSum lowAt 45 45 64674419 = 0 := by
    exact tail_branch (t := 44) (i := 45) (n := 64674419) (by decide) shard278704 shard454827

  exact shard454828

end CompactEndpoint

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

theorem a279487_endpoint :
    ∑ s ∈ (Finset.Icc 1 64674419).powerset.filter (fun t => ∑ i ∈ t, i^4 = 64674419),
      (-1 : ℤ)^s.card = 0 :=
  CompactEndpoint.endpoint_subset CompactEndpoint.endpoint_tail

theorem OMA.solution : OMA.R_oeis_a279487_R1.H1 := by
  change OMA.S_oeis_a279487.c 64674419 = 0
  exact a279487_endpoint
