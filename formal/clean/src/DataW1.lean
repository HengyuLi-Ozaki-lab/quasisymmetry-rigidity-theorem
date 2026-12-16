import BaseW1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2000000000
set_option maxRecDepth 240000

noncomputable def pivotW1 : Term55 :=
  (.sub (.mul (.pow (.atom 0) 4) (.add (.add (.atom 23) (.atom 3)) (.mul (.atom 2) (.pow (.atom 1) 2)))) (.atom 2))

noncomputable def PW1 : Term55 :=
  (.mul (.atom 2) originalP59)

noncomputable def RW1 : Term55 :=
  (.mul (.atom 2) originalP59.der)

noncomputable def HW1 : Term55 :=
  (.sub (.mul (.lit 24) (.add originalH59 (.mul (.mul (.mul (.atom 2) (.pow (.atom 0) 2)) (.atom 23)) originalP59))) (.mul (.add (.add (.add (.mul (.mul (.neg (.lit 44)) (.pow (.atom 0) 2)) (.add (.atom 3) (.mul (.atom 2) (.pow (.atom 1) 2)))) (.mul (.lit 6) (.atom 4))) (.div (.mul (.lit 82) (.atom 2)) (.pow (.atom 0) 2))) (.div (.mul (.lit 12) (.atom 8)) (.atom 2))) PW1))

noncomputable def GW1 : Term55 :=
  (.sub (.sub (.mul (.mul (.lit 12) (.atom 2)) originalG59) (.mul (.add (.mul (.mul (.lit 69) (.pow (.atom 0) 2)) (.pow (.atom 23) 2)) (.mul (.mul (.mul (.lit 78) (.pow (.atom 0) 2)) (.atom 1)) (.atom 24))) PW1)) (.mul (.mul (.mul (.mul (.lit 112) (.pow (.atom 0) 2)) (.atom 1)) (.atom 23)) RW1))

noncomputable def pW1 : Term55 :=
  (.mul (.lit 2) (.add (.mul (.pow (.atom 0) 4) (.pow (.atom 24) 2)) (.mul pivotW1 (.atom 25))))

noncomputable def rW1 : Term55 :=
  (.mul (.lit 2) (.add (.mul (.mul (.mul (.lit 3) (.pow (.atom 0) 4)) (.atom 24)) (.atom 25)) (.mul pivotW1 (.atom 26))))

noncomputable def hW1 : Term55 :=
  (.mul (.mul (.mul (.lit 6) (.pow (.atom 0) 2)) (.atom 2)) (.sub (.add (.sub (.mul (.mul (.neg (.lit 5)) (.pow (.atom 0) 4)) (.pow (.atom 23) 4)) (.mul (.mul (.mul (.mul (.lit 13) (.pow (.atom 0) 4)) (.atom 1)) (.pow (.atom 23) 2)) (.atom 24))) (.mul (.lit 4) (.pow (.atom 24) 2))) (.mul (.mul (.lit 8) (.atom 1)) (.atom 26))))

noncomputable def gW1 : Term55 :=
  (.mul (.mul (.lit 24) (.pow (.atom 0) 2)) (.add (.add (.mul (.mul (.mul (.lit 4) (.pow (.atom 0) 4)) (.pow (.atom 23) 2)) (.pow (.atom 24) 2)) (.mul (.atom 24) (.atom 26))) (.pow (.atom 25) 2)))

theorem checkPW1 : check59 2 3 2 (codeW1 (.sub PW1 pW1)) = true := by decide +kernel

theorem checkRW1 : check59 3 4 3 (codeW1 (.sub RW1 rW1)) = true := by decide +kernel

theorem checkHW1 : check59 4 3 3 (codeW1 (.sub HW1 hW1)) = true := by decide +kernel

theorem checkGW1 : check59 4 5 4 (codeW1 (.sub GW1 gW1)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
