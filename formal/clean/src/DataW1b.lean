import BaseW1b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2000000000
set_option maxRecDepth 240000

noncomputable def pivotW1b : Term55 :=
  (.sub (.atom 17) (.mul (.mul (.atom 2) (.atom 1)) (.atom 0)))

noncomputable def PW1b : Term55 :=
  (.mul (.mul (.atom 2) (.pow (.atom 0) 4)) originalP59)

noncomputable def RW1b : Term55 :=
  (.mul (.mul (.atom 2) (.pow (.atom 0) 5)) originalP59.der)

noncomputable def HW1b : Term55 :=
  (.sub (.mul (.mul (.lit 3) (.pow (.atom 0) 6)) originalH59) (.div (.mul (.add (.sub (.add (.mul (.mul (.lit 6) (.pow (.atom 0) 2)) (.atom 4)) (.div (.mul (.mul (.lit 12) (.pow (.atom 0) 2)) (.atom 8)) (.atom 2))) (.mul (.mul (.lit 32) (.pow (.atom 0) 4)) (.add (.mul (.atom 2) (.pow (.atom 1) 2)) (.atom 3)))) (.mul (.lit 70) (.atom 2))) PW1b) (.lit 8)))

noncomputable def GW1b : Term55 :=
  (.sub (.sub (.sub (.mul (.mul (.mul (.lit 3) (.pow (.atom 2) 2)) (.pow (.atom 0) 8)) principalG59) (.div (.mul (.mul (.add (.add (.add (.mul (.mul (.mul (.lit 56) (.atom 2)) (.pow (.atom 1) 2)) (.pow (.atom 0) 4)) (.mul (.mul (.lit 48) (.atom 3)) (.pow (.atom 0) 4))) (.mul (.mul (.lit 24) (.pow (.atom 0) 2)) (.atom 4))) (.mul (.lit 88) (.atom 2))) (.atom 17)) RW1b) (.lit 8))) (.div (.mul (.mul (.mul (.sub (.mul (.mul (.lit 48) (.pow (.atom 0) 4)) (.add (.mul (.atom 2) (.pow (.atom 1) 2)) (.atom 3))) (.mul (.lit 192) (.atom 2))) (.atom 0)) (.atom 18)) PW1b) (.lit 8))) (.div (.mul (.mul (.add (.mul (.mul (.neg (.lit 48)) (.pow (.atom 0) 4)) (.add (.mul (.atom 2) (.pow (.atom 1) 2)) (.atom 3))) (.mul (.lit 192) (.atom 2))) (.pow (.atom 17) 2)) PW1b) (.lit 8)))

noncomputable def pW1b : Term55 :=
  (.mul (.lit 8) (.add (.sub (.mul (.lit 5) (.pow (.atom 17) 4)) (.mul (.mul (.mul (.lit 7) (.atom 0)) (.pow (.atom 17) 2)) (.atom 18))) (.mul (.pow (.atom 0) 2) (.add (.pow (.atom 18) 2) (.mul pivotW1b (.atom 19))))))

noncomputable def rW1b : Term55 :=
  (.mul (.lit 8) (.add (.add (.sub (.sub (.add (.mul (.neg (.lit 20)) (.pow (.atom 17) 5)) (.mul (.mul (.mul (.lit 41) (.atom 0)) (.pow (.atom 17) 3)) (.atom 18))) (.mul (.mul (.mul (.lit 16) (.pow (.atom 0) 2)) (.atom 17)) (.pow (.atom 18) 2))) (.mul (.mul (.mul (.lit 9) (.pow (.atom 0) 2)) (.pow (.atom 17) 2)) (.atom 19))) (.mul (.mul (.mul (.lit 3) (.pow (.atom 0) 3)) (.atom 18)) (.atom 19))) (.mul (.mul (.pow (.atom 0) 3) pivotW1b) (.atom 20))))

noncomputable def hW1b : Term55 :=
  (.mul (.lit 6) (.add (.mul (.mul (.add (.atom 3) (.mul (.atom 2) (.pow (.atom 1) 2))) (.pow (.atom 0) 4)) (.sub (.add (.add (.mul (.neg (.pow (.atom 0) 3)) (.atom 20)) (.mul (.pow (.atom 0) 2) (.pow (.atom 18) 2))) (.mul (.mul (.mul (.lit 32) (.atom 0)) (.pow (.atom 17) 2)) (.atom 18))) (.mul (.lit 16) (.pow (.atom 17) 4)))) (.mul (.atom 2) (.add (.sub (.add (.mul (.pow (.atom 0) 3) (.atom 20)) (.mul (.pow (.atom 0) 2) (.pow (.atom 18) 2))) (.mul (.mul (.mul (.lit 41) (.atom 0)) (.pow (.atom 17) 2)) (.atom 18))) (.mul (.lit 65) (.pow (.atom 17) 4))))))

noncomputable def gW1b : Term55 :=
  (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.mul (.lit 24) (.atom 2)) (.pow (.atom 0) 4)) (.atom 20)) (.atom 18)) (.mul (.mul (.mul (.lit 24) (.atom 2)) (.pow (.atom 0) 4)) (.pow (.atom 19) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 264) (.atom 2)) (.pow (.atom 0) 3)) (.atom 17)) (.atom 18)) (.atom 19))) (.mul (.mul (.mul (.mul (.lit 192) (.atom 2)) (.pow (.atom 0) 2)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2))) (.mul (.mul (.mul (.mul (.lit 1032) (.atom 2)) (.atom 0)) (.pow (.atom 17) 4)) (.atom 18))) (.mul (.mul (.lit 1200) (.atom 2)) (.pow (.atom 17) 6)))

theorem checkPW1b : check59 2 3 2 (codeW1b (.sub PW1b pW1b)) = true := by decide +kernel

theorem checkRW1b : check59 3 4 3 (codeW1b (.sub RW1b rW1b)) = true := by decide +kernel

theorem checkHW1b : check59 4 3 3 (codeW1b (.sub HW1b hW1b)) = true := by decide +kernel

theorem checkGW1b : check59 4 5 4 (codeW1b (.sub GW1b gW1b)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
