import Mathlib

/-! Unnormalized symmetric Hahn polynomials for the hypergeometric law on a
balanced sample of m of 2m slots. Parameters are rational so the polynomial
identities also hold at the ends of the discrete supports. -/
namespace Kashyap.Hahn

def raise (m b : ℚ) (f : ℚ → ℚ) (x : ℚ) : ℚ :=
  x*(m-b+x)*f (x-1) - (b-x)*(m-x)*f x

def H : ℕ → ℚ → ℚ → ℚ → ℚ
  | 0, _, _, _ => 1
  | l+1, m, b, x => raise m b (H l (m-1) (b-1)) x

private theorem commutator (m b : ℚ) (f : ℚ → ℚ) (x : ℚ) :
    raise m b f (x+1) - raise m b f x =
    raise (m-1) (b-1) (fun y => f (y+1)-f y) x + 2*m*f x := by
  simp only [raise,add_sub_cancel_right,sub_add_cancel]
  ring

/-- Taking a forward difference lowers degree and removes one slot from
both the block and its complement. -/
theorem difference (l : ℕ) (m b x : ℚ) :
    H (l+1) m b (x+1)-H (l+1) m b x = ((l:ℚ)+1)*(2*m-l)*H l (m-1) (b-1) x := by
  induction l generalizing m b x with
  | zero => simp [H,raise]; ring
  | succ l ih =>
    change raise m b (H (l+1) (m-1) (b-1)) (x+1)-raise m b _ x = _
    rw [commutator]
    simp_rw [ih]
    simp only [H,raise,Nat.cast_succ]
    ring

/-- Looking at the complementary block multiplies degree l by (-1)^l. -/
theorem complement (l : ℕ) (m b x : ℚ) :
    H l m (2*m-b) (m-x) = (-1:ℚ)^l * H l m b x := by
  induction l generalizing m b x with
  | zero => simp [H]
  | succ l ih =>
    simp only [H,raise]
    rw [show 2*m-b-1=2*(m-1)-(b-1) by ring,show m-x-1=(m-1)-x by ring,
      ih (m-1) (b-1) x,show m-x=(m-1)-(x-1) by ring,ih (m-1) (b-1) (x-1),pow_succ]
    ring

/-- Falling factorial in a rational parameter, for the endpoint value. -/
def fall : ℕ → ℚ → ℚ
  | 0, _ => 1
  | l+1, x => x*fall l (x-1)

theorem at_zero (l : ℕ) (m b : ℚ) : H l m b 0 = (-1:ℚ)^l*fall l b*fall l m := by
  induction l generalizing m b with
  | zero => simp [H,fall]
  | succ l ih => simp [H,raise,fall,ih,pow_succ]; ring

private theorem fall_last (l : ℕ) (x : ℚ) : fall (l+1) x = fall l x*(x-l) := by
  induction l generalizing x with
  | zero => simp [fall]
  | succ l ih =>
    change x*fall (l+1) (x-1) = (x*fall l (x-1))*(x-(l+1:ℕ))
    rw [ih]; push_cast; ring

/-- The coefficient of degree l when two slots are removed outside the block. -/
def top (l m : ℚ) := (2*m-l+1)*(2*m-l) / ((2*m-2*l+1)*(2*m-2*l))

/-- The magnitude of the coefficient of degree l-2 in the same change. -/
def lower (l m b : ℚ) := (b-l+2)*(b-l+1)*(m-l+1)*l*(l-1)/(2*(2*m-2*l+1))

private theorem zero_connection (r : ℕ) (m b : ℚ) (hm : (r:ℚ)+2 < m) :
    H (r+2) m b 0 = top (r+2) m*H (r+2) (m-1) b 0-
      lower (r+2) m b*H r (m-1) b 0 := by
  simp only [at_zero]
  have fb := fall_last (r+1) b
  have fm := fall_last (r+1) (m-1)
  have fm' : fall (r+2) m = m*fall (r+1) (m-1) := rfl
  rw [fb,fm',fm,fall_last r b,fall_last r (m-1)]
  simp only [top,lower,Nat.cast_succ,pow_add,pow_two,neg_one_mul]
  field_simp (disch := first | positivity | linarith only [hm])
  ring

def rate (l m : ℚ) := l*(2*m-l+1)

theorem difference_all (l : ℕ) (m b x : ℚ) :
    H l m b (x+1)-H l m b x = rate l m*H (l-1) (m-1) (b-1) x := by
  cases l with
  | zero => simp [H,rate]
  | succ l =>
    rw [difference]
    simp only [Nat.add_sub_cancel,rate,Nat.cast_succ]
    ring

private theorem top_rate (l m : ℚ) (_hm : l < m) :
    top l m*rate l (m-1) = rate l m * top (l-1) (m-1) := by
  unfold top rate
  rw [show 2*(m-1)-2*(l-1) = 2*m-2*l by ring]
  field_simp [show 2*m-2*l+1 ≠ 0 by linarith only [_hm],show 2*m-2*l ≠ 0 by linarith only [_hm]]
  ring

private theorem lower_rate (l m b : ℚ) (_hm : l < m) :
    lower l m b*rate (l-2) (m-1) = rate l m*lower (l-1) (m-1) (b-1) := by
  unfold lower rate
  rw [show 2*(m-1)-2*(l-1) = 2*m-2*l by ring]
  field_simp [show 2*m-2*l+1 ≠ 0 by linarith only [_hm]]
  ring

/-- On an exterior deletion the two degrees have opposite coefficients. -/
theorem connection (l : ℕ) (m b : ℚ) (hm : (l:ℚ) < m) (x : ℕ) :
    H l m b x = top l m*H l (m-1) b x - lower l m b*H (l-2) (m-1) b x := by
  induction l using Nat.strong_induction_on generalizing m b x with
  | h l ih =>
    rcases l with _|l
    · simp [H,top,lower,show 2*m+1 ≠ 0 by linarith,show m ≠ 0 by exact ne_of_gt hm]
    rcases l with _|r
    · norm_num at hm
      change H 1 m b x = top 1 m*H 1 (m-1) b x-lower 1 m b*H 0 (m-1) b x
      norm_num [H,raise,top,lower]
      field_simp (disch := first | positivity | linarith only [hm]); ring
    · change H (r+2) m b x = top ((r+2:ℕ):ℚ) m * H (r+2) (m-1) b x - lower ((r+2:ℕ):ℚ) m b * H (r+2-2) (m-1) b x
      rw [Nat.add_sub_cancel]
      push_cast
      have hr : (r:ℚ)+2 < m := by push_cast at hm; linarith only [hm]
      induction x with
      | zero => simpa using zero_connection r m b hr
      | succ x prev =>
        let L : ℚ := (r:ℚ)+2
        have back := ih (r+1) (by omega) (m-1) (b-1) (by push_cast; linarith only [hr]) x
        have d0 := difference_all (r+2) m b x
        have d1 := difference_all (r+2) (m-1) b x
        have d2 := difference_all r (m-1) b x
        have ir : r+1-2=r-1 := by omega
        simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,show r+2-1=r+1 by omega,ir] at d0 d1 back
        rw [Nat.cast_succ]
        change H (r+2) m b ((x:ℚ)+1) = top L m*H (r+2) (m-1) b ((x:ℚ)+1)-lower L m b*H r (m-1) b ((x:ℚ)+1)
        have htop := top_rate L m hr
        have hlower := lower_rate L m b hr
        rw [show L-1=(r:ℚ)+1 by dsimp [L]; ring] at htop hlower
        rw [show L-2=(r:ℚ) by dsimp [L]; ring] at hlower
        have rr : rate L m * H (r+1) (m-1) (b-1) x =
            (top L m*rate L (m-1))*H (r+1) (m-1-1) (b-1) x -
            (lower L m b*rate r (m-1))*H (r-1) (m-1-1) (b-1) x := by
          rw [back,htop,hlower]
          ring
        dsimp only [L] at rr ⊢
        linear_combination (norm := ring_nf) prev + d0 - (top ((r:ℚ)+2) m)*d1 + (lower ((r:ℚ)+2) m b)*d2 + rr

theorem top_pos {l m : ℚ} (hl : 0 ≤ l) (hm : l < m) : 0 < top l m := by
  unfold top
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

theorem lower_nonneg {l : ℕ} {m b : ℚ} (hl : (l:ℚ) ≤ b) (hm : (l:ℚ) < m) :
    0 ≤ lower l m b := by
  cases l with
  | zero => simp [lower]
  | succ l =>
    unfold lower
    push_cast at *
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)) (by positivity)) (by linarith [Nat.cast_nonneg (α:=ℚ) l])) (by linarith)

end Kashyap.Hahn
