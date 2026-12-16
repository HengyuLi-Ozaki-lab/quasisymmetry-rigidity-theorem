import SlopeW1b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2000000000
set_option maxRecDepth 240000

noncomputable def pkW1c : Term55 :=
  (.sub (.atom 17) (.mul (.mul (.atom 2) (.atom 0)) (.atom 1)))

noncomputable def pjW1c : Term55 :=
  (.sub (.mul (.pow (.atom 0) 6) (.add (.add (.atom 23) (.atom 3)) (.mul (.atom 2) (.pow (.atom 1) 2)))) (.mul (.atom 2) (.pow (.atom 0) 2)))

noncomputable def PW1c : Term55 :=
  (.mul (.mul (.atom 2) (.pow (.atom 0) 2)) originalP59)

noncomputable def RW1c : Term55 :=
  (.mul (.mul (.atom 2) (.pow (.atom 0) 2)) originalP59.der)

noncomputable def GW1c : Term55 :=
  (.mul (.mul (.atom 2) (.pow (.atom 0) 4)) principalG59)

noncomputable def pW1c : Term55 :=
  (.mul (.lit 2) (.add (.add (.add (.mul (.lit 4) (.pow (.atom 18) 2)) (.mul (.pow (.atom 0) 6) (.pow (.atom 24) 2))) (.mul (.mul (.lit 4) pkW1c) (.atom 19))) (.mul pjW1c (.atom 25))))

noncomputable def rW1c : Term55 :=
  (.mul (.lit 2) (.add (.add (.mul (.lit 3) (.add (.mul (.mul (.lit 4) (.atom 18)) (.atom 19)) (.mul (.mul (.pow (.atom 0) 6) (.atom 24)) (.atom 25)))) (.mul (.mul (.lit 4) pkW1c) (.atom 20))) (.mul pjW1c (.atom 26))))

noncomputable def gW1c : Term55 :=
  (.mul (.lit 2) (.add (.mul (.lit 4) (.add (.mul (.atom 18) (.atom 20)) (.pow (.atom 19) 2))) (.mul (.pow (.atom 0) 6) (.add (.mul (.atom 24) (.atom 26)) (.pow (.atom 25) 2)))))

theorem checkPW1c : check59 2 4 1 (runCode (.sub PW1c pW1c)) = true := by decide +kernel

theorem checkRW1c : check59 3 5 2 (runCode (.sub RW1c rW1c)) = true := by decide +kernel

theorem checkGW1c : check59 4 6 3 (runCode (.sub GW1c gW1c)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
