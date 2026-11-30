import FormalConjectures.Wikipedia.RowlandSequence
import Mathlib

/-! A bounded-index form of the crossing argument of F. Chamizo, D. Raboso and S. Ruiz-Cabello,
On Rowland’s sequence, Proposition 3.2. The block-jump lemmas below are by @galkatz373,
from lefttosolve2/open-math-agents#129332 (b0a26a79a8e9227df6abb1204b3f4887e3e3b8a6).
The barrier and bounded-index specialization are by @edjez. -/

namespace RowlandPrimeBarrier
open RowlandSequence

private theorem rowlandSeq_succ_eq {n : ℕ} (hn : 2 ≤ n) :
    rowlandSeq n = rowlandSeq (n - 1) + Nat.gcd n (rowlandSeq (n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp [rowlandSeq]

private theorem rowlandDiff_eq_gcd {n : ℕ} (hn : 2 ≤ n) :
    rowlandDiff n = Nat.gcd n (rowlandSeq (n - 1)) := by
  unfold rowlandDiff
  rw [rowlandSeq_succ_eq hn, Nat.add_sub_cancel_left]

private theorem gcd_step_eq {n₁ j : ℕ} (hn₁ : 3 ≤ n₁) (hj : 1 ≤ j) :
    Nat.gcd (n₁ + j) (3 * n₁ + j - 1) = Nat.gcd (n₁ + j) (2 * n₁ - 1) := by
  have h1 : 3 * n₁ + j - 1 = (2 * n₁ - 1) + (n₁ + j) := by omega
  rw [h1, Nat.gcd_add_self_right]

private theorem minFac_odd_prime {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    m.minFac.Prime ∧ 3 ≤ m.minFac ∧ m.minFac % 2 = 1 := by
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hne2 : m.minFac ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hge3 : 3 ≤ m.minFac := by have := hp.two_le; omega
  have hmod2 : m.minFac % 2 = 1 := by
    have : m.minFac % 2 = 0 ∨ m.minFac % 2 = 1 := by omega
    rcases this with h0 | h1
    · exfalso
      have h2d : 2 ∣ m.minFac := Nat.dvd_iff_mod_eq_zero.mpr h0
      have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h2d
      omega
    · exact h1
  exact ⟨hp, hge3, hmod2⟩

private theorem gcd_eq_one_before_jump {n₁ j : ℕ} (hn₁ : 3 ≤ n₁) (hj1 : 1 ≤ j)
    (hjlt : j < ((2 * n₁ - 1).minFac - 1) / 2) :
    Nat.gcd (n₁ + j) (2 * n₁ - 1) = 1 := by
  set m := 2 * n₁ - 1
  have hm3 : 3 ≤ m := by omega
  have hmodd : m % 2 = 1 := by omega
  have ⟨hp, hp3, hpodd⟩ := minFac_odd_prime hm3 hmodd
  by_contra hne1
  set g := Nat.gcd (n₁ + j) m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hq_prime : g.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_g : g.minFac ∣ g := Nat.minFac_dvd g
  have hq_dvd_nj : g.minFac ∣ n₁ + j := hq_dvd_g.trans (Nat.gcd_dvd_left _ _)
  have hq_dvd_m : g.minFac ∣ m := hq_dvd_g.trans (Nat.gcd_dvd_right _ _)
  have hq_ge_p : m.minFac ≤ g.minFac := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_m
  have hq_dvd_2nj : g.minFac ∣ 2 * (n₁ + j) := dvd_mul_of_dvd_right hq_dvd_nj 2
  have hq_dvd_diff : g.minFac ∣ 2 * j + 1 := by
    have hsub : 2 * (n₁ + j) - m = 2 * j + 1 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hq_dvd_2nj hq_dvd_m
  have hq_le : g.minFac ≤ 2 * j + 1 := Nat.le_of_dvd (by omega) hq_dvd_diff
  omega

private theorem gcd_eq_minFac_at_jump {n₁ : ℕ} (hn₁ : 3 ≤ n₁) :
    Nat.gcd (n₁ + ((2 * n₁ - 1).minFac - 1) / 2) (2 * n₁ - 1) = (2 * n₁ - 1).minFac := by
  set m := 2 * n₁ - 1
  set p := m.minFac
  have hm3 : 3 ≤ m := by omega
  have hmodd : m % 2 = 1 := by omega
  have ⟨hp, hp3, hpodd⟩ := minFac_odd_prime hm3 hmodd
  set k := (p - 1) / 2
  have h2k : 2 * k + 1 = p := by omega
  have h2n : 2 * (n₁ + k) = m + p := by omega
  have hcop2 : Nat.Coprime 2 m :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
  have h1 : Nat.gcd (2 * (n₁ + k)) m = Nat.gcd (n₁ + k) m :=
    hcop2.gcd_mul_left_cancel (n₁ + k)
  rw [← h1, h2n, add_comm, Nat.gcd_add_self_left, Nat.gcd_comm]
  exact Nat.gcd_eq_right (Nat.minFac_dvd m)

private theorem block_jump {n₁ : ℕ} (hn₁ : 3 ≤ n₁) (hseq : rowlandSeq n₁ = 3 * n₁) :
    let p := (2 * n₁ - 1).minFac
    let n₂ := n₁ + (p - 1) / 2
    3 ≤ n₂ ∧ rowlandDiff n₂ = p ∧ rowlandSeq n₂ = 3 * n₂ := by
  set m := 2 * n₁ - 1
  set p := m.minFac
  set k := (p - 1) / 2
  have hm3 : 3 ≤ m := by omega
  have hmodd : m % 2 = 1 := by omega
  have ⟨hp, hp3, hpodd⟩ := minFac_odd_prime hm3 hmodd
  have hk1 : 1 ≤ k := by omega
  have h2k : 2 * k + 1 = p := by omega
  have hlin : ∀ j : ℕ, j < k → rowlandSeq (n₁ + j) = 3 * n₁ + j := by
    intro j
    induction j with
    | zero => intro _; simpa using hseq
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hge2 : 2 ≤ n₁ + (i + 1) := by omega
      rw [rowlandSeq_succ_eq hge2]
      have hsub : n₁ + (i + 1) - 1 = n₁ + i := by omega
      rw [hsub, hprev]
      have hstep : 3 * n₁ + i = 3 * n₁ + (i + 1) - 1 := by omega
      rw [hstep, gcd_step_eq hn₁ (by omega : 1 ≤ i + 1),
          gcd_eq_one_before_jump hn₁ (by omega : 1 ≤ i + 1) hi]
      omega
  have hpred : rowlandSeq (n₁ + k - 1) = 3 * n₁ + k - 1 := by
    have h1 : n₁ + k - 1 = n₁ + (k - 1) := by omega
    rw [h1, hlin (k - 1) (by omega)]
    omega
  have hge2 : 2 ≤ n₁ + k := by omega
  have hdiff : rowlandDiff (n₁ + k) = p := by
    rw [rowlandDiff_eq_gcd hge2, hpred, gcd_step_eq hn₁ hk1]
    exact gcd_eq_minFac_at_jump hn₁
  have hval : rowlandSeq (n₁ + k) = 3 * (n₁ + k) := by
    rw [rowlandSeq_succ_eq hge2, hpred, gcd_step_eq hn₁ hk1, gcd_eq_minFac_at_jump hn₁]
    change 3 * n₁ + k - 1 + p = 3 * (n₁ + k)
    omega
  exact ⟨by omega, hdiff, hval⟩

/-- At the first block crossing `M`, the increment is a prime which cannot divide `M`. -/
private theorem cross_from (M r : ℕ) (hr : 3 ≤ r) (ha : rowlandSeq r = 3*r) (hm : 2*r-1 < M) :
    ∃ j, 2 ≤ j ∧ M < 2*j ∧ j ≤ M ∧ (rowlandDiff j).Prime ∧ ¬ rowlandDiff j ∣ M := by
  let m := 2*r-1
  let p := m.minFac
  let s := r+(p-1)/2
  have hm3 : 3 ≤ m := by dsimp [m]; omega
  have modd : m % 2 = 1 := by dsimp [m]; omega
  obtain ⟨hp,h3,ho⟩ := minFac_odd_prime hm3 modd
  have h2s : 2*s-1 = m+p-1 := by dsimp [s,m]; omega
  have hs := block_jump hr ha
  change 3 ≤ s ∧ rowlandDiff s = p ∧ rowlandSeq s = 3*s at hs
  change m < M at hm
  by_cases hnext : 2*s-1 < M
  · exact cross_from M s hs.1 hs.2.2 hnext
  · have hpd : p ∣ m := Nat.minFac_dvd m
    have hpm := Nat.le_of_dvd (by omega : 0 < m) hpd
    refine ⟨s,by omega,by omega,by omega,hs.2.1 ▸ hp,?_⟩
    rw [hs.2.1]
    intro hdiv
    have := Nat.le_of_dvd (by omega : 0 < M-m) (Nat.dvd_sub hdiv hpd)
    omega
termination_by M-(2*r-1)
decreasing_by
  change M-(2*s-1) < M-m
  omega

/-- For every `M > 5`, the interval `(M/2,M]` contains a prime Rowland increment coprime to `M`. -/
theorem crossing (M : ℕ) (hM : 5 < M) :
    ∃ j, 2 ≤ j ∧ M < 2*j ∧ j ≤ M ∧ (rowlandDiff j).Prime ∧ ¬ rowlandDiff j ∣ M :=
  cross_from M 3 (by decide) (by decide) hM

/-- In particular the prime increments are unbounded, with a finite index bound for every B. -/
theorem unbounded (B : ℕ) : ∃ j, 2 ≤ j ∧ j ≤ 6*B.factorial ∧
    B < rowlandDiff j ∧ (rowlandDiff j).Prime := by
  obtain ⟨j,hj,_,hu,hp,hd⟩ := crossing (6*B.factorial) (by have := B.factorial_pos; omega)
  refine ⟨j,hj,hu,?_,hp⟩
  by_contra! h
  exact hd ((Nat.dvd_factorial hp.pos h).trans (dvd_mul_left _ _))

#print axioms crossing
#print axioms unbounded
end RowlandPrimeBarrier
