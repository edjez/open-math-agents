import Erdos64SparseSix

/-! Sharp order cutoffs for two-degenerate graphs of edge deficit two through six. -/

namespace Erdos64Sparse
open SimpleGraph
open scoped Classical

/-- The order-nine transition table also certifies stricter cutoffs by ending it earlier. -/
private def prefixLevels (stop n : ℕ) : List Pattern :=
  if n < stop then Certificate.levels n else []

private def deficitTwo : GrowthCertificate 2 2 where
  levels := prefixLevels 2
  first := ⟨Certificate.level1[0], List.Mem.head _, rfl⟩
  next n pos small := by interval_cases n <;> decide +kernel
  empty := rfl

private def deficitThree : GrowthCertificate 3 4 where
  levels := prefixLevels 4
  first := ⟨Certificate.level1[0], List.Mem.head _, rfl⟩
  next n pos small := by interval_cases n <;> decide +kernel
  empty := rfl

private def deficitFour : GrowthCertificate 4 6 where
  levels := prefixLevels 6
  first := ⟨Certificate.level1[0], List.Mem.head _, rfl⟩
  next n pos small := by interval_cases n <;> decide +kernel
  empty := rfl

def maxOrder : ℕ → ℕ
  | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 8 | 6 => 10 | _ => 0

/-- An edge deficit of 2, 3, 4, 5, or 6 bounds the order by 1, 3, 5, 8, or 10. -/
theorem order_of_small_deficit (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (absent : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ Q) (low : Low Q)
    (d : ℕ) (lower : 2 ≤ d) (upper : d ≤ 6) (eqn : Q.edgeFinset.card + d = 2*Fintype.card W) :
    Fintype.card W ≤ maxOrder d := by
  have cutoff {deficit stop : ℕ} (cert : GrowthCertificate deficit stop) (pos : 0 < stop)
      (dense : 2*Fintype.card W ≤ Q.edgeFinset.card + deficit) : Fintype.card W < stop := by
    by_contra! large
    have h := edge_bound_of_certificate cert pos _ W Q rfl large low
      (absent 2 (by decide)) (absent 3 (by decide))
    omega
  interval_cases d
  · exact Nat.le_of_lt_succ (cutoff deficitTwo (by decide) eqn.ge)
  · exact Nat.le_of_lt_succ (cutoff deficitThree (by decide) eqn.ge)
  · exact Nat.le_of_lt_succ (cutoff deficitFour (by decide) eqn.ge)
  · exact Nat.le_of_lt_succ (cutoff deficitFive (by decide) eqn.ge)
  · exact Nat.le_of_lt_succ (cutoff deficitSix (by decide) eqn.ge)

end Erdos64Sparse
