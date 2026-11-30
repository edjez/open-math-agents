import Erdos64TwoDefectResult
import Erdos64ApexOfficial

/-! The complete bounded apex statement follows from the unrestricted two-defect certificate. -/
namespace Erdos64TwoDefectChecker

theorem bounded_apex_H1 : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.H1 := by
  apply Erdos64ApexOfficial.apex_H1_of_two_defects_21
  intro V fin G dec marks large small cap floor ordinary
  exact dyadic_of_two_defects G marks large small cap floor ordinary

#print axioms bounded_apex_H1

end Erdos64TwoDefectChecker
