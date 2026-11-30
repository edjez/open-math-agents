import Mathlib.Tactic

/-! A parity obstruction for any odd orbit size in the thirteen incidence patterns
of the 492-vertex cubic base. Entries of x count the three port choices in
each vertex orbit. The rows correspond to the thirteen displayed 14-cycles
in obstruction_492.py, in the same order. -/
namespace Erdos64PortParity

set_option maxHeartbeats 2000000

def outsideMarks (x : ℕ → ℤ) : Fin 13 → ℤ :=
  ![2 * x 8 + x 10 + x 11 + 2 * x 17 + 2 * x 25 + x 28 + x 29 + 2 * x 30 + 2 * x 33,
    x 7 + x 8 + x 10 + x 11 + 2 * x 17 + 2 * x 21 + x 22 + x 23 + x 25 + x 26 + 2 * x 35,
    x 6 + 2 * x 21 + x 22 + x 23 + x 25 + x 26 + x 28 + x 29 + 2 * x 30 + x 33 + x 34 + x 35,
    2 * x 6 + x 7 + x 8 + 3 * x 9 + x 10 + x 11 + 2 * x 17 + 3 * x 24,
    x 4 + x 5 + 2 * x 8 + 2 * x 12 + 2 * x 16 + x 22 + x 23 + 2 * x 25 + 2 * x 35,
    x 4 + x 5 + 2 * x 7 + 2 * x 12 + 2 * x 16 + x 22 + x 23 + 2 * x 26 + 2 * x 35,
    2 * x 3 + x 4 + x 5 + x 7 + x 8 + x 10 + x 11 + 2 * x 12 + x 15 + x 16 + x 17 + x 24,
    2 * x 2 + x 10 + x 11 + 2 * x 13 + 2 * x 15 + 2 * x 20 + x 28 + x 29 + 2 * x 32,
    x 1 + x 2 + x 4 + x 5 + 2 * x 14 + x 18 + x 20 + 2 * x 27 + x 28 + x 29 + 2 * x 32,
    x 1 + x 2 + x 4 + x 5 + 2 * x 9 + x 10 + x 11 + x 12 + x 13 + x 14 + 2 * x 15 + x 19,
    2 * x 1 + x 10 + x 11 + 2 * x 13 + 2 * x 15 + 2 * x 18 + x 28 + x 29 + 2 * x 32,
    x 0 + x 18 + x 20 + x 22 + x 23 + 2 * x 27 + x 28 + x 29 + x 30 + x 31 + x 32 + 2 * x 34,
    2 * x 0 + x 1 + x 2 + 3 * x 3 + x 4 + x 5 + 2 * x 14 + 3 * x 19]

private theorem forced_equalities (d : Fin 13 → ℤ) (e : Fin 6 → ℤ)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (balance : 16 * d 0 + 10 * d 1 + 40 * d 2 + 30 * d 3 + 9 * d 4 + 25 * d 5 + 10 * d 6 + 20 * d 7 + 16 * d 8 + 16 * d 9 + 20 * d 10 + 44 * d 11 + 28 * d 12 + 8 * e 0 + 44 * e 1 + 28 * e 2 + 36 * e 3 + 112 * e 4 + 56 * e 5 = 0) :
    d 0 = 0 ∧ d 8 = 0 ∧ d 9 = 0 := by
  have d0 := hd 0
  have d1 := hd 1
  have d2 := hd 2
  have d3 := hd 3
  have d4 := hd 4
  have d5 := hd 5
  have d6 := hd 6
  have d7 := hd 7
  have d8 := hd 8
  have d9 := hd 9
  have d10 := hd 10
  have d11 := hd 11
  have d12 := hd 12
  have e0 := he 0
  have e1 := he 1
  have e2 := he 2
  have e3 := he 3
  have e4 := he 4
  have e5 := he 5
  omega

theorem obstruction (n : ℤ) (hn : Odd n) (x : ℕ → ℤ) (hx : ∀ i, 0 ≤ x i)
    (total : ∀ i : Fin 12, x (3*i.val) + x (3*i.val+1) + x (3*i.val+2) = n)
    (cover : ∀ c : Fin 13, 5*n ≤ outsideMarks x c) : False := by
  have t0 : x 0 + x 1 + x 2 = n := total 0
  have t1 : x 3 + x 4 + x 5 = n := total 1
  have t2 : x 6 + x 7 + x 8 = n := total 2
  have t3 : x 9 + x 10 + x 11 = n := total 3
  have t4 : x 12 + x 13 + x 14 = n := total 4
  have t5 : x 15 + x 16 + x 17 = n := total 5
  have t6 : x 18 + x 19 + x 20 = n := total 6
  have t7 : x 21 + x 22 + x 23 = n := total 7
  have t8 : x 24 + x 25 + x 26 = n := total 8
  have t9 : x 27 + x 28 + x 29 = n := total 9
  have t10 : x 30 + x 31 + x 32 = n := total 10
  have t11 : x 33 + x 34 + x 35 = n := total 11
  have balance :
      16 * (outsideMarks x 0 - 5*n) + 10 * (outsideMarks x 1 - 5*n) + 40 * (outsideMarks x 2 - 5*n) + 30 * (outsideMarks x 3 - 5*n) + 9 * (outsideMarks x 4 - 5*n) + 25 * (outsideMarks x 5 - 5*n) + 10 * (outsideMarks x 6 - 5*n) + 20 * (outsideMarks x 7 - 5*n) + 16 * (outsideMarks x 8 - 5*n) + 16 * (outsideMarks x 9 - 5*n) + 20 * (outsideMarks x 10 - 5*n) + 44 * (outsideMarks x 11 - 5*n) + 28 * (outsideMarks x 12 - 5*n)
        + 8 * x 13 + 44 * x 16 + 28 * x 21 + 36 * x 27 + 112 * x 31 + 56 * x 33 = 0 := by
    change 16 * (2 * x 8 + x 10 + x 11 + 2 * x 17 + 2 * x 25 + x 28 + x 29 + 2 * x 30 + 2 * x 33 - 5*n) + 10 * (x 7 + x 8 + x 10 + x 11 + 2 * x 17 + 2 * x 21 + x 22 + x 23 + x 25 + x 26 + 2 * x 35 - 5*n) + 40 * (x 6 + 2 * x 21 + x 22 + x 23 + x 25 + x 26 + x 28 + x 29 + 2 * x 30 + x 33 + x 34 + x 35 - 5*n) + 30 * (2 * x 6 + x 7 + x 8 + 3 * x 9 + x 10 + x 11 + 2 * x 17 + 3 * x 24 - 5*n) + 9 * (x 4 + x 5 + 2 * x 8 + 2 * x 12 + 2 * x 16 + x 22 + x 23 + 2 * x 25 + 2 * x 35 - 5*n) + 25 * (x 4 + x 5 + 2 * x 7 + 2 * x 12 + 2 * x 16 + x 22 + x 23 + 2 * x 26 + 2 * x 35 - 5*n) + 10 * (2 * x 3 + x 4 + x 5 + x 7 + x 8 + x 10 + x 11 + 2 * x 12 + x 15 + x 16 + x 17 + x 24 - 5*n) + 20 * (2 * x 2 + x 10 + x 11 + 2 * x 13 + 2 * x 15 + 2 * x 20 + x 28 + x 29 + 2 * x 32 - 5*n) + 16 * (x 1 + x 2 + x 4 + x 5 + 2 * x 14 + x 18 + x 20 + 2 * x 27 + x 28 + x 29 + 2 * x 32 - 5*n) + 16 * (x 1 + x 2 + x 4 + x 5 + 2 * x 9 + x 10 + x 11 + x 12 + x 13 + x 14 + 2 * x 15 + x 19 - 5*n) + 20 * (2 * x 1 + x 10 + x 11 + 2 * x 13 + 2 * x 15 + 2 * x 18 + x 28 + x 29 + 2 * x 32 - 5*n) + 44 * (x 0 + x 18 + x 20 + x 22 + x 23 + 2 * x 27 + x 28 + x 29 + x 30 + x 31 + x 32 + 2 * x 34 - 5*n) + 28 * (2 * x 0 + x 1 + x 2 + 3 * x 3 + x 4 + x 5 + 2 * x 14 + 3 * x 19 - 5*n) + 8 * x 13 + 44 * x 16 + 28 * x 21 + 36 * x 27 + 112 * x 31 + 56 * x 33 = 0
    linear_combination 100 * t0 + 104 * t1 + 100 * t2 + 122 * t3 + 104 * t4 + 122 * t5 + 100 * t6 + 128 * t7 + 100 * t8 + 156 * t9 + 156 * t10 + 128 * t11
  let extra : Fin 6 → ℕ := ![13, 16, 21, 27, 31, 33]
  obtain ⟨u0, u8, u9⟩ := forced_equalities (fun i => outsideMarks x i - 5*n)
    (fun i => x (extra i)) (fun i => sub_nonneg.mpr (cover i)) (fun i => hx _) balance
  have c0 : outsideMarks x 0 = 5*n := sub_eq_zero.mp u0
  have c8 : outsideMarks x 8 = 5*n := sub_eq_zero.mp u8
  have c9 : outsideMarks x 9 = 5*n := sub_eq_zero.mp u9
  have parity : 2 * (x 1 + x 2 + x 4 + x 5 + x 8 + x 9 + x 10 + x 11 + x 14 + x 15 + x 17 + x 25 + x 27 + x 28 + x 29 + x 30 + x 32 + x 33) = 13*n := by
    change 2 * x 8 + x 10 + x 11 + 2 * x 17 + 2 * x 25 + x 28 + x 29 + 2 * x 30 + 2 * x 33 = 5*n at c0
    change x 1 + x 2 + x 4 + x 5 + 2 * x 14 + x 18 + x 20 + 2 * x 27 + x 28 + x 29 + 2 * x 32 = 5*n at c8
    change x 1 + x 2 + x 4 + x 5 + 2 * x 9 + x 10 + x 11 + x 12 + x 13 + x 14 + 2 * x 15 + x 19 = 5*n at c9
    linear_combination c0 + c8 + c9 - t4 - t6
  obtain ⟨k, hk⟩ := hn
  omega

end Erdos64PortParity
