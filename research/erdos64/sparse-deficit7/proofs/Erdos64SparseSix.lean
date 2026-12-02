import Erdos64SparseBound
import Erdos64SparseSixCertificate

/-! The deficit-six certificate gives the order-eleven bound. -/

namespace Erdos64Sparse
open SimpleGraph
open scoped Classical

def deficitSix : GrowthCertificate 6 11 where
  levels := SixCertificate.levels
  first := ⟨SixCertificate.level1[0], List.Mem.head _, rfl⟩
  next n pos small := by
    interval_cases n
    · exact SixCertificate.checked1
    · exact SixCertificate.checked2
    · exact SixCertificate.checked3
    · exact SixCertificate.checked4
    · exact SixCertificate.checked5
    · exact SixCertificate.checked6
    · exact SixCertificate.checked7
    · exact SixCertificate.checked8
    · exact SixCertificate.checked9
    · exact SixCertificate.checked10
  empty := rfl

/-- Every C4/C8-free two-degenerate graph on at least eleven vertices has at most 2n−7 edges. -/
theorem edge_bound_of_low_degree_eleven :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → 11 ≤ n →
    (∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj], K ⊑ G → K.minDegree ≤ 2) →
    ¬cycleGraph 4 ⊑ G → ¬cycleGraph 8 ⊑ G → G.edgeFinset.card ≤ 2*n-7 := by
  intro n V fin G dec card large low no4 no8
  have h := edge_bound_of_certificate deficitSix (by decide) n V G card large low no4 no8
  omega

end Erdos64Sparse
