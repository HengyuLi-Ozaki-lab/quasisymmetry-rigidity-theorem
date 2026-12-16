import AssemblyW1d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 240000
noncomputable def G_rCoefW1e : Term55 :=
  (.add (.add (.add (.mul (.mul (.mul (.mul (.lit 56) (.atom 2)) (.atom 1)) (.pow (.atom 0) 2)) F_uW1c) (.mul (.mul (.mul (.mul (.lit 14) (.atom 2)) (.pow (.atom 1) 2)) (.pow (.atom 0) 4)) (.atom 17))) (.mul (.mul (.mul (.lit 12) (.atom 3)) (.pow (.atom 0) 4)) (.atom 17))) (.mul (.mul (.mul (.lit 6) (.atom 4)) (.pow (.atom 0) 2)) (.atom 17)))

noncomputable def G_hCoefW1e : Term55 :=
  (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.atom 1)) (.pow (.atom 0) 2)) (.atom 17))

noncomputable def G_pCoefW1e : Term55 :=
  (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.lit 72) (.atom 2)) (.atom 1)) (.pow (.atom 0) 2)) F_uW1c) (.atom 17)) (.mul (.mul (.mul (.mul (.lit 39) (.atom 2)) (.atom 1)) (.pow (.atom 0) 2)) F_VW1c)) (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.pow (.atom 1) 2)) (.pow (.atom 0) 4)) (.sub F_vW1c (.pow (.atom 17) 2)))) (.mul (.mul (.mul (.lit 12) (.atom 3)) (.pow (.atom 0) 4)) (.sub F_vW1c (.pow (.atom 17) 2))))

noncomputable def G_FullW1e : Term55 :=
  (.sub (.add (.sub (.mul (.mul (.mul (.lit 6) (.atom 2)) (.pow (.atom 0) 4)) GW1c) (.mul G_rCoefW1e Q_DW1d)) (.mul G_hCoefW1e (.mul (.pow (.atom 0) 5) originalH59))) (.mul G_pCoefW1e F_PW1c))

noncomputable def G_TopW1e : Term55 :=
  (.mul (.atom 2) (.sub (.add (.sub (.add (.add (.add (.sub (.add (.sub (.add (.add (.add (.add (.add (.add (.add (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.add (.add (.mul (.mul (.lit 132) (.pow F_uW1c 4)) F_vW1c) (.mul (.mul (.lit 288) (.pow F_uW1c 4)) (.pow (.atom 17) 2))) (.mul (.mul (.mul (.lit 570) (.pow F_uW1c 3)) F_VW1c) (.atom 17))) (.mul (.mul (.lit 69) (.pow F_uW1c 3)) F_WW1c)) (.mul (.mul (.lit 117) (.pow F_uW1c 2)) (.pow F_VW1c 2))) (.mul (.mul (.lit 372) (.pow F_uW1c 2)) (.pow F_vW1c 2))) (.mul (.mul (.mul (.lit 316) (.pow F_uW1c 2)) F_vW1c) (.pow (.atom 17) 2))) (.mul (.mul (.mul (.lit 556) (.pow F_uW1c 2)) F_wW1c) (.atom 17))) (.mul (.mul (.lit 48) (.pow F_uW1c 2)) F_tW1c)) (.mul (.mul (.lit 668) (.pow F_uW1c 2)) (.pow (.atom 17) 4))) (.mul (.mul (.mul (.mul (.lit 1796) F_uW1c) F_VW1c) F_vW1c) (.atom 17))) (.mul (.mul (.mul (.lit 108) F_uW1c) F_VW1c) F_wW1c)) (.mul (.mul (.mul (.lit 944) F_uW1c) F_VW1c) (.pow (.atom 17) 3))) (.mul (.mul (.mul (.lit 24) F_uW1c) F_WW1c) F_vW1c)) (.mul (.mul (.mul (.lit 956) F_uW1c) F_WW1c) (.pow (.atom 17) 2))) (.mul (.mul (.mul (.lit 128) F_uW1c) F_RW1c) (.atom 17))) (.mul (.mul (.lit 12) (.pow F_VW1c 2)) F_vW1c)) (.mul (.mul (.lit 872) (.pow F_VW1c 2)) (.pow (.atom 17) 2))) (.mul (.mul (.mul (.lit 348) F_VW1c) F_WW1c) (.atom 17))) (.mul (.mul (.lit 12) F_VW1c) F_RW1c)) (.mul (.lit 12) (.pow F_WW1c 2))) (.mul (.lit 384) (.pow F_vW1c 3))) (.mul (.mul (.lit 640) (.pow F_vW1c 2)) (.pow (.atom 17) 2))) (.mul (.mul (.mul (.lit 384) F_vW1c) F_wW1c) (.atom 17))) (.mul (.mul (.lit 48) F_vW1c) F_tW1c)) (.mul (.mul (.lit 4672) F_vW1c) (.pow (.atom 17) 4))) (.mul (.lit 48) (.pow F_wW1c 2))) (.mul (.mul (.lit 1200) F_wW1c) (.pow (.atom 17) 3))) (.mul (.mul (.lit 176) F_tW1c) (.pow (.atom 17) 2))) (.mul (.lit 4000) (.pow (.atom 17) 6))))


theorem checkGW1e :
    check59 4 5 4 (runCode (.sub G_FullW1e G_TopW1e)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
