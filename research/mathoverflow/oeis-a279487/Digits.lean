import Mathlib

namespace PackedSubset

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

end PackedSubset
