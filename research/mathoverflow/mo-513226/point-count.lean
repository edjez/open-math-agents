import Mathlib

/-!
For the curve y² = x³ + 1 over a prime field of order 2 modulo 3,
projection to y is a bijection on affine points. Including the point at
infinity gives p+1 points, hence Frobenius trace zero.
-/

namespace SplitJacobian

/-- The inverse exponent of cubing is 2*(p/3)+1 when p is 2 modulo 3. -/
private theorem cube_root_power (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) (z : ZMod p) :
    (z ^ (2 * (p / 3) + 1)) ^ 3 = z := by
  by_cases hz : z = 0
  · simp [hz]
  have h := FiniteField.pow_card_sub_one_eq_one z hz
  rw [ZMod.card p] at h
  rw [← pow_mul, show (2 * (p / 3) + 1) * 3 = (p - 1) * 2 + 1 by omega,
    pow_succ, pow_mul, h]
  simp

/-- Each ordinate determines a unique point of the affine cubic. -/
def affinePointsEquiv (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) :
    {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + 1} ≃ ZMod p where
  toFun P := P.1.2
  invFun y := ⟨((y^2 - 1) ^ (2 * (p / 3) + 1), y), by
    dsimp
    rw [cube_root_power p hp]
    ring⟩
  left_inv P := by
    obtain ⟨⟨x, y⟩, h⟩ := P
    apply Subtype.ext
    apply Prod.ext
    · change (y ^ 2 - 1) ^ (2 * (p / 3) + 1) = x
      change y ^ 2 = x ^ 3 + 1 at h
      rw [h, add_sub_cancel_right, ← pow_mul, Nat.mul_comm, pow_mul]
      exact cube_root_power p hp x
    · rfl
  right_inv _ := rfl

theorem num_affine_points (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) :
    Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + 1} = p := by
  rw [Nat.card_congr (affinePointsEquiv p hp), Nat.card_eq_fintype_card, ZMod.card]

open WeierstrassCurve.Affine

def cubic (K : Type*) [Field K] : WeierstrassCurve.Affine K := ⟨0, 0, 0, 0, 1⟩

/-- The horizontal inflection tangent at (0,1) gives a point of order three. -/
theorem three_dvd_projective_count (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    3 ∣ Nat.card (cubic (ZMod p)).Point := by
  let E := cubic (ZMod p)
  have two : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p)) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have regular : E.Nonsingular 0 1 := by
    simp [nonsingular_iff', equation_iff, E, cubic, two]
  let P : E.Point := .some 0 1 regular
  have hneg : (1 : ZMod p) ≠ E.negY 0 1 := by
    simp only [E, cubic, negY, zero_mul, sub_zero]
    intro h
    exact two (by linear_combination h)
  have dbl : P + P = -P := by
    change Point.some 0 1 regular + Point.some 0 1 regular = -Point.some 0 1 regular
    rw [Point.add_of_Y_ne' hneg]
    apply congrArg Neg.neg
    have hs : E.slope 0 0 1 1 = 0 := by
      rw [slope_of_Y_ne rfl hneg]
      simp [E, cubic]
    simp only [hs, Point.some.injEq, addX, negAddY]
    simp [E, cubic]
  have torsion : 3 • P = 0 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul, two_nsmul, dbl, neg_add_cancel]
  have order : addOrderOf P = 3 :=
    addOrderOf_eq_prime torsion (Point.some_ne_zero regular)
  rw [← order]
  exact addOrderOf_dvd_natCard P

/-- In characteristics above three the affine cubic is smooth at every solution. -/
private theorem regular_iff (p : ℕ) [Fact p.Prime] (hp : 3 < p) (x y : ZMod p) :
    (cubic (ZMod p)).Nonsingular x y ↔ y^2 = x^3 + 1 := by
  have nz (n : ℕ) (h : 0 < n) (hn : n < p) : (n : ZMod p) ≠ 0 := fun bad =>
    (Nat.not_dvd_of_pos_of_lt h hn) ((ZMod.natCast_eq_zero_iff n p).mp bad)
  have two : (2 : ZMod p) ≠ 0 := nz 2 (by decide) (by omega)
  have three : (3 : ZMod p) ≠ 0 := nz 3 (by decide) hp
  rw [nonsingular_iff', equation_iff]
  simp only [cubic, zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by
      rintro rfl
      simp [hy] at h
    exact Or.inl (mul_ne_zero three (pow_ne_zero 2 hx))
  · exact Or.inr (mul_ne_zero two hy)

/-- Over every good prime in the example the Frobenius trace is zero exactly
in the residue class 2 modulo 3. -/
theorem projective_count_iff (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    Nat.card (cubic (ZMod p)).Point = p + 1 ↔ p % 3 = 2 := by
  constructor
  · intro h
    have dvd := three_dvd_projective_count p hp
    omega
  · intro hr
    let e := (cubic (ZMod p)).nonsingularPointEquiv.trans
      (Equiv.subtypeEquivRight (fun xy : ZMod p × ZMod p => regular_iff p hp xy.1 xy.2)).optionCongr
    rw [Nat.card_congr e]
    change Nat.card (Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + 1}) = p + 1
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, num_affine_points p hr]

end SplitJacobian
