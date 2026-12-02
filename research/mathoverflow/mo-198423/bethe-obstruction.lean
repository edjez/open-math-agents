import Mathlib

namespace KashyapBethe

open scoped BigOperators

private theorem log_sum_le {a : Fin 3 → ℝ} {C : ℝ}
    (ha : ∀ j, 0 < a j) (hC : 0 < C)
    (hpair : ∀ j k, j ≠ k → a j * a k ≤ C) :
    (∑ j, Real.log (a j)) ≤ 3 * Real.log C / 2 := by
  have pair_log (j k : Fin 3) (hjk : j ≠ k) :
      Real.log (a j) + Real.log (a k) ≤ Real.log C := by
    rw [← Real.log_mul (ha j).ne' (ha k).ne']
    exact (Real.log_le_log_iff (mul_pos (ha j) (ha k)) hC).2 (hpair j k hjk)
  have h01 := pair_log 0 1 (by decide)
  have h02 := pair_log 0 2 (by decide)
  have h12 := pair_log 1 2 (by decide)
  rw [Fin.sum_univ_three]
  linarith

/-- Pairwise upper bounds at each vertex of `K₃,₃` also bound the common
product of the two factors on an edge. -/
theorem edge_product_le_pair_bound {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (l r : Fin 3 → Fin 3 → ℝ) (hl : ∀ i j, 0 < l i j) (hr : ∀ i j, 0 < r i j)
    (hedge : ∀ i j, l i j * r i j = D)
    (hrow : ∀ i j k, j ≠ k → l i j * l i k ≤ C)
    (hcol : ∀ j i k, i ≠ k → r i j * r k j ≤ C) :
    D ≤ C := by
  have row_total : (∑ i, ∑ j, Real.log (l i j)) ≤ 3 * (3 * Real.log C / 2) := by
    calc
      (∑ i, ∑ j, Real.log (l i j)) ≤ ∑ _ : Fin 3, 3 * Real.log C / 2 :=
        Finset.sum_le_sum (fun i _ => log_sum_le (hl i) hC (hrow i))
      _ = _ := by simp
  have col_total : (∑ j, ∑ i, Real.log (r i j)) ≤ 3 * (3 * Real.log C / 2) := by
    calc
      (∑ j, ∑ i, Real.log (r i j)) ≤ ∑ _ : Fin 3, 3 * Real.log C / 2 :=
        Finset.sum_le_sum (fun j _ => log_sum_le (fun i => hr i j) hC (hcol j))
      _ = _ := by simp
  have log_edge (i j : Fin 3) : Real.log (l i j) + Real.log (r i j) = Real.log D := by
    rw [← Real.log_mul (hl i j).ne' (hr i j).ne', hedge i j]
  have total :
      (∑ i, ∑ j, Real.log (l i j)) + (∑ j, ∑ i, Real.log (r i j)) =
        9 * Real.log D := by
    calc
      _ = ∑ i, ∑ j, (Real.log (l i j) + Real.log (r i j)) := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun j i => Real.log (r i j))]
      _ = _ := by simp [log_edge]; ring
  apply (Real.log_le_log_iff hD hC).1
  linarith

/-- The Newton discriminant bounds for the three blocks of four slots are
incompatible with the edge weights for quota two. -/
theorem no_strict_minority_split (l r : Fin 3 → Fin 3 → ℝ)
    (hl : ∀ i j, 0 < l i j) (hr : ∀ i j, 0 < r i j)
    (hedge : ∀ i j, l i j * r i j = 16 / 7)
    (hrow : ∀ i j k, j ≠ k → l i j * l i k ≤ 16 / 9)
    (hcol : ∀ j i k, i ≠ k → r i j * r k j ≤ 16 / 9) : False := by
  have h := edge_product_le_pair_bound (by norm_num : (0 : ℝ) < 16 / 9)
    (by norm_num : (0 : ℝ) < 16 / 7) l r hl hr hedge hrow hcol
  norm_num at h

end KashyapBethe
