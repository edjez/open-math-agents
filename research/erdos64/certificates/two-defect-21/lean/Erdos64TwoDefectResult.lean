import Erdos64SmallFiniteCertificate
import Erdos64TwoDefectMinimal
import Erdos64TwoDefectD2
import Erdos64TwoDefectD3
import Erdos64TwoDefectD4
import Erdos64TwoDefectD5
import Erdos64TwoDefectD6
import Erdos64TwoDefectD7
import Erdos64TwoDefectD8
import Erdos64TwoDefectD9
import Erdos64TwoDefectD10
import Erdos64TwoDefectD11
import Erdos64TwoDefectD12
import Erdos64TwoDefectD13
import Erdos64TwoDefectD14
import Erdos64TwoDefectD15
import Erdos64TwoDefectD16
import Erdos64TwoDefectD17
import Erdos64TwoDefectD18
import Erdos64TwoDefectD19
import Erdos64TwoDefectD20

namespace Erdos64TwoDefectChecker
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open SimpleGraph

theorem two_defect_21 : TwoDefectClaim.{u} := by
  apply finite_of_seeds Erdos64SmallFiniteCertificate.finite (minimal_model Erdos64SmallFiniteCertificate.finite)
  intro d lo hi
  interval_cases d
  · exact Distance2.seed
  · exact Distance3.seed
  · exact Distance4.seed
  · exact Distance5.seed
  · exact Distance6.seed
  · exact Distance7.seed
  · exact Distance8.seed
  · exact Distance9.seed
  · exact Distance10.seed
  · exact Distance11.seed
  · exact Distance12.seed
  · exact Distance13.seed
  · exact Distance14.seed
  · exact Distance15.seed
  · exact Distance16.seed
  · exact Distance17.seed
  · exact Distance18.seed
  · exact Distance19.seed
  · exact Distance20.seed

theorem dyadic_of_two_defects {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (marks : Finset V) (large : 3 ≤ Fintype.card V)
    (small : Fintype.card V ≤ 21) (cap : marks.card ≤ 2) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v ∉ marks, 3 ≤ G.degree v) :
    ∃ k : ℕ, 2 ≤ k ∧ SimpleGraph.cycleGraph (2^k) ⊑ G := by
  rcases two_defect_21 V G marks large small cap floor ordinary with h | h | h
  · exact ⟨2,by decide,h⟩
  · exact ⟨3,by decide,h⟩
  · exact ⟨4,by decide,h⟩

#print axioms two_defect_21
#print axioms dyadic_of_two_defects
end Erdos64TwoDefectChecker
