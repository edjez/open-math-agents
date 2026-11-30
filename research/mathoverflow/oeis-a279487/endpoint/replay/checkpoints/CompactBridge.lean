import SplitBridge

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
