import JointCases143
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 190000
noncomputable def tailW1f : Term55 :=
  (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.add (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.mul (.mul (.lit 24) F_VW1c) (.atom 2)) (.pow (.atom 1) 2)) (.pow (.atom 0) 4)) (.atom 17)) (.mul (.mul (.mul (.mul (.mul (.lit 34) F_VW1c) (.atom 2)) (.atom 1)) (.pow (.atom 0) 2)) F_uW1c)) (.mul (.mul (.mul (.lit 4) F_VW1c) (.atom 2)) (.atom 17))) (.mul (.mul (.mul (.mul (.lit 24) F_VW1c) (.atom 3)) (.pow (.atom 0) 4)) (.atom 17))) (.mul (.mul (.mul (.mul (.lit 4) F_WW1c) (.atom 2)) (.pow (.atom 1) 2)) (.pow (.atom 0) 4))) (.mul (.mul (.lit 4) F_WW1c) (.atom 2))) (.mul (.mul (.mul (.lit 4) F_WW1c) (.atom 3)) (.pow (.atom 0) 4))) (.mul (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.pow (.atom 1) 2)) (.pow (.atom 0) 4)) F_uW1c) (.pow (.atom 17) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.pow (.atom 1) 2)) (.pow (.atom 0) 4)) F_uW1c) F_vW1c)) (.mul (.mul (.mul (.mul (.mul (.lit 70) (.atom 2)) (.atom 1)) (.pow (.atom 0) 2)) (.pow F_uW1c 2)) (.atom 17))) (.mul (.mul (.mul (.mul (.lit 96) (.atom 2)) (.atom 1)) (.pow (.atom 0) 2)) (.pow (.atom 17) 3))) (.mul (.mul (.mul (.mul (.mul (.lit 120) (.atom 2)) (.atom 1)) (.pow (.atom 0) 2)) (.atom 17)) F_vW1c)) (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 1)) (.pow (.atom 0) 2)) F_wW1c)) (.mul (.mul (.lit 11) (.atom 2)) (.pow F_uW1c 3))) (.mul (.mul (.mul (.lit 88) (.atom 2)) F_uW1c) (.pow (.atom 17) 2))) (.mul (.mul (.mul (.lit 36) (.atom 2)) F_uW1c) F_vW1c)) (.mul (.mul (.mul (.mul (.lit 16) (.atom 3)) (.pow (.atom 0) 4)) F_uW1c) (.pow (.atom 17) 2))) (.mul (.mul (.mul (.mul (.lit 16) (.atom 3)) (.pow (.atom 0) 4)) F_uW1c) F_vW1c))
noncomputable def leftW1f : Term55 := .mul (.mul (.lit 2) (.atom 0)) (.sub F_PW1c F_pW1c)
theorem checkTailW1f : check59 3 2 2 (runCode (.sub leftW1f tailW1f)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
