import ReflectW1c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 260000

noncomputable def Q_rW1d : Term55 :=
  (.mul (.lit 2) (.sub (.sub (.add (.add (.sub (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul F_uW1c F_RW1c) (.mul (.mul (.lit 4) F_tW1c) (.atom 17))) (.mul (.mul (.mul (.lit 10) (.pow F_uW1c 2)) F_vW1c) (.atom 17))) (.mul (.mul (.lit 2) (.pow F_uW1c 2)) F_wW1c)) (.mul (.mul (.lit 4) (.pow F_uW1c 2)) (.pow (.atom 17) 3))) (.mul (.mul (.mul (.lit 10) F_uW1c) F_VW1c) F_vW1c)) (.mul (.mul (.mul (.lit 22) F_uW1c) F_VW1c) (.pow (.atom 17) 2))) (.mul (.mul (.mul (.lit 10) F_uW1c) F_WW1c) (.atom 17))) (.mul (.mul (.lit 10) (.pow F_VW1c 2)) (.atom 17))) (.mul (.mul (.lit 3) F_VW1c) F_WW1c)) (.mul (.mul (.lit 64) (.pow F_vW1c 2)) (.atom 17))) (.mul (.mul (.lit 12) F_vW1c) F_wW1c)) (.mul (.mul (.lit 164) F_vW1c) (.pow (.atom 17) 3))) (.mul (.mul (.lit 36) F_wW1c) (.pow (.atom 17) 2))) (.mul (.lit 80) (.pow (.atom 17) 5))))

noncomputable def Q_cW1d : Term55 :=
  (.sub (.add (.add (.add (.mul (.neg (.lit 24)) F_tW1c) (.mul (.lit 72) (.pow F_vW1c 2))) (.mul (.mul (.lit 432) F_vW1c) (.pow (.atom 17) 2))) (.mul (.mul (.lit 48) F_wW1c) (.atom 17))) (.mul (.lit 144) (.pow (.atom 17) 4)))

noncomputable def Q_dW1d : Term55 :=
  (.sub (.sub (.sub (.add (.add (.sub (.sub (.sub (.mul (.neg (.lit 24)) F_RW1c) (.mul (.mul (.lit 78) (.pow F_uW1c 3)) (.atom 17))) (.mul (.mul (.lit 39) (.pow F_uW1c 2)) F_VW1c)) (.mul (.mul (.mul (.lit 228) F_uW1c) F_vW1c) (.atom 17))) (.mul (.mul (.lit 12) F_uW1c) F_wW1c)) (.mul (.mul (.lit 192) F_uW1c) (.pow (.atom 17) 3))) (.mul (.mul (.lit 144) F_VW1c) F_vW1c)) (.mul (.mul (.lit 468) F_VW1c) (.pow (.atom 17) 2))) (.mul (.mul (.lit 252) F_WW1c) (.atom 17)))

noncomputable def Q_fW1d : Term55 :=
  (.add (.add (.sub (.add (.add (.add (.add (.add (.add (.sub (.mul (.lit 24) F_tW1c) (.mul (.lit 15) (.pow F_uW1c 4))) (.mul (.mul (.lit 278) (.pow F_uW1c 2)) F_vW1c)) (.mul (.mul (.lit 2) (.pow F_uW1c 2)) (.pow (.atom 17) 2))) (.mul (.mul (.mul (.lit 396) F_uW1c) F_VW1c) (.atom 17))) (.mul (.mul (.lit 82) F_uW1c) F_WW1c)) (.mul (.lit 94) (.pow F_VW1c 2))) (.mul (.lit 304) (.pow F_vW1c 2))) (.mul (.mul (.lit 2944) F_vW1c) (.pow (.atom 17) 2))) (.mul (.mul (.lit 280) F_wW1c) (.atom 17))) (.mul (.lit 2960) (.pow (.atom 17) 4)))

noncomputable def Q_HW1d : Term55 :=
  (.sub (.mul (.mul (.mul (.lit 12) (.atom 2)) (.atom 0)) (.sub F_HW1c F_hW1c)) (.mul (.sub (.add (.mul (.mul (.mul (.lit 3) (.atom 2)) (.pow (.atom 0) 2)) (.atom 4)) (.mul (.mul (.lit 6) (.pow (.atom 0) 2)) (.atom 8))) (.mul (.mul (.lit 22) (.add (.mul (.pow (.atom 2) 2) (.pow (.atom 1) 2)) (.mul (.atom 2) (.atom 3)))) (.pow (.atom 0) 4))) F_PW1c))

noncomputable def Q_DW1d : Term55 :=
  (.mul (.mul (.atom 2) (.pow (.atom 0) 5)) originalP59.der)

noncomputable def Q_gW1d : Term55 :=
  (.add (.add (.mul (.mul (.add (.mul (.pow (.atom 2) 2) (.pow (.atom 1) 2)) (.mul (.atom 2) (.atom 3))) (.pow (.atom 0) 4)) Q_cW1d) (.mul (.mul (.mul (.pow (.atom 2) 2) (.atom 1)) (.pow (.atom 0) 2)) Q_dW1d)) (.mul (.pow (.atom 2) 2) Q_fW1d))

theorem checkDW1d : check59 4 4 3 (runCode (.sub Q_DW1d Q_rW1d)) = true := by decide +kernel

theorem checkHW1d : check59 4 3 3 (runCode (.sub Q_HW1d Q_gW1d)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
