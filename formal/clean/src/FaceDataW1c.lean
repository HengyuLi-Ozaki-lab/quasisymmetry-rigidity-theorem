import SlopeW1b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2000000000
set_option maxRecDepth 240000

noncomputable def F_vW1c : Term55 :=
  (.mul (.atom 0) (.atom 18))

noncomputable def F_wW1c : Term55 :=
  (.mul (.pow (.atom 0) 2) (.atom 19))

noncomputable def F_tW1c : Term55 :=
  (.mul (.pow (.atom 0) 3) (.atom 20))

noncomputable def F_uW1c : Term55 :=
  (.mul (.pow (.atom 0) 3) (.atom 23))

noncomputable def F_VW1c : Term55 :=
  (.mul (.pow (.atom 0) 4) (.atom 24))

noncomputable def F_WW1c : Term55 :=
  (.mul (.pow (.atom 0) 5) (.atom 25))

noncomputable def F_RW1c : Term55 :=
  (.mul (.pow (.atom 0) 6) (.atom 26))

noncomputable def F_PW1c : Term55 :=
  (.mul (.mul (.atom 2) (.pow (.atom 0) 4)) originalP59)

noncomputable def F_HW1c : Term55 :=
  (.add (.mul (.pow (.atom 0) 5) originalH59) (.mul F_uW1c F_PW1c))

noncomputable def F_pW1c : Term55 :=
  (.mul (.lit 2) (.add (.add (.sub (.add (.add (.add (.add (.add (.mul (.mul (.lit 2) (.pow F_uW1c 2)) F_vW1c) (.mul (.mul (.lit 2) (.pow F_uW1c 2)) (.pow (.atom 17) 2))) (.mul (.mul (.mul (.lit 6) F_uW1c) F_VW1c) (.atom 17))) (.mul F_uW1c F_WW1c)) (.pow F_VW1c 2)) (.mul (.lit 4) (.pow F_vW1c 2))) (.mul (.mul (.lit 28) (.pow (.atom 17) 2)) F_vW1c)) (.mul (.mul (.lit 4) (.atom 17)) F_wW1c)) (.mul (.lit 20) (.pow (.atom 17) 4))))

noncomputable def F_hW1c : Term55 :=
  (.mul (.lit 2) (.add (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.mul (.atom 17) F_RW1c) (.mul F_tW1c F_uW1c)) (.mul (.mul (.lit 3) F_uW1c) (.pow F_vW1c 2))) (.mul (.mul (.mul (.lit 18) F_uW1c) F_vW1c) (.pow (.atom 17) 2))) (.mul (.mul (.mul (.lit 2) F_uW1c) F_wW1c) (.atom 17))) (.mul (.mul (.lit 6) F_uW1c) (.pow (.atom 17) 4))) (.mul (.mul (.mul (.lit 15) F_VW1c) F_vW1c) (.atom 17))) (.mul F_VW1c F_wW1c)) (.mul (.mul (.lit 6) F_VW1c) (.pow (.atom 17) 3))) (.mul F_WW1c F_vW1c)) (.mul (.mul (.lit 7) F_WW1c) (.pow (.atom 17) 2))))

theorem checkFPW1c : check59 3 3 2 (runCode (.sub F_PW1c F_pW1c)) = true := by decide +kernel

theorem checkFHW1c : check59 4 4 3 (runCode (.sub F_HW1c F_hW1c)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
