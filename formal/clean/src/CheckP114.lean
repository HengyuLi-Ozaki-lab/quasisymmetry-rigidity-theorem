import Shift114
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000000
set_option maxRecDepth 240000

noncomputable def xP114 : Term55 :=
  (.add (.mul (.lit 3) (.mul (.atom 2) W74)) (.add (.mul (.mul (.neg (.lit 3)) (.atom 7)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 2) (.pow (.atom 2) 2))) (.mul (.mul (.div (.neg (.lit 1)) (.lit 2)) (.atom 2)) (.mul W74 (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.pow (.atom 4) 2))))))

noncomputable def yP114 : Term55 :=
  (.add (.add (.mul (.lit 6) (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.pow (.atom 2) 2))) (.add (.mul (.mul (.neg (.lit 4)) (.atom 6)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.pow (.atom 2) 2))) (.mul (.mul (.div (.neg (.lit 1)) (.lit 2)) (.pow (.inv (.pow (.atom 0) 2)) 2)) (.mul (.pow (.atom 2) 2) (.pow (.atom 4) 2))))) (.add (.mul (.mul (.atom 3) (.atom 4)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.pow (.atom 2) 2))) (.add (.mul (.mul (.lit 2) (.atom 2)) (.mul (.atom 3) (.mul (.atom 8) (.pow (.inv (.pow (.atom 0) 2)) 1)))) (.mul (.mul (.lit 3) (.atom 2)) (.mul (.atom 7) (.mul W74 (.pow (.inv (.pow (.atom 0) 2)) 1)))))))

noncomputable def cP114 : Term55 :=
  (.add (.add (.add (.add (.mul (.neg (.lit 4)) (.mul (.atom 3) (.pow (.atom 2) 3))) (.mul (.lit 2) (.mul (.pow (.inv (.pow (.atom 0) 2)) 2) (.pow (.atom 2) 4)))) (.add (.mul (.lit 2) (.mul (.pow (.atom 2) 2) (.pow W74 2))) (.mul (.atom 3) (.mul (.atom 6) (.pow (.atom 2) 3))))) (.add (.add (.mul (.mul (.div (.lit 1) (.lit 2)) (.atom 4)) (.mul (.pow (.atom 2) 3) (.pow (.atom 3) 2))) (.mul (.mul (.neg (.lit 1)) (.atom 5)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.pow (.atom 2) 3)))) (.add (.mul (.mul (.neg (.lit 2)) (.atom 6)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 2) (.pow (.atom 2) 4))) (.mul (.mul (.neg (.lit 2)) (.atom 6)) (.mul (.pow (.atom 2) 2) (.pow W74 2)))))) (.add (.add (.add (.mul (.mul (.neg (.lit 2)) (.atom 8)) (.mul (.pow (.atom 2) 2) (.pow (.atom 3) 2))) (.mul (.mul (.lit 3) (.atom 4)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.pow (.atom 2) 3)))) (.add (.mul (.mul (.atom 2) (.atom 3)) (.mul (.atom 8) (.pow W74 2))) (.mul (.mul (.atom 3) (.atom 8)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 2) (.pow (.atom 2) 3))))) (.add (.add (.mul (.mul (.div (.lit 1) (.lit 2)) (.atom 3)) (.mul (.atom 4) (.mul (.pow (.inv (.pow (.atom 0) 2)) 2) (.pow (.atom 2) 4)))) (.mul (.mul (.div (.lit 1) (.lit 2)) (.atom 3)) (.mul (.atom 4) (.mul (.pow (.atom 2) 2) (.pow W74 2))))) (.add (.mul (.mul (.neg (.lit 3)) (.atom 3)) (.mul (.atom 7) (.mul W74 (.pow (.atom 2) 2)))) (.mul (.mul (.div (.neg (.lit 1)) (.lit 2)) (.atom 3)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.mul (.pow (.atom 2) 3) (.pow (.atom 4) 2))))))))

noncomputable def linP114 : Term55 :=
  .mul (.pow (.atom 0) 2) (.add (.add (.mul xP114 (vec97 0).1) (.mul yP114 (vec97 0).2)) cP114)

noncomputable def qP114_0 : Term55 :=
  (.add (.add (.mul (.div (.lit 1) (.lit 2)) (.mul (.atom 2) (.atom 3))) (.mul (.lit 2) (.mul (.pow (.inv (.pow (.atom 0) 2)) 2) (.pow (.atom 2) 2)))) (.add (.mul (.div (.lit 3) (.lit 2)) (.mul (vec97 0).2 (.pow (.inv (.pow (.atom 0) 2)) 1))) (.mul (.mul (.neg (.lit 1)) (.atom 2)) (.mul (.atom 4) (.pow (.inv (.pow (.atom 0) 2)) 1)))))

noncomputable def quadP114 : Term55 :=
  (.mul qP114_0 (pair97 false 0 0))

theorem okqP114_0 : check81 4 0 (runCode qP114_0) = true := by decide +kernel

theorem checkP114 :
    zeroCheck (runCode (.sub rem100
      (.add linP114 quadP114))) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
