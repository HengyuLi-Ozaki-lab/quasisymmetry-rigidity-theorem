import Jets97
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000000
set_option maxRecDepth 250000

noncomputable def face97H : Term55 :=
  .sub (.mul (.neg (.lit 2)) (.add (pair97 true 0 3) (pair97 true 1 2)))
    (.mul (.mul (.pow (.atom 0) 2) (.atom 2)) (vec97 2).2)

noncomputable def part97H0 : Term55 :=
  (.mul (.neg (.lit 2)) (.mul (vec97 2).2 (.inv (.atom 2))))

noncomputable def part97H1 : Term55 :=
  (.mul (.div (.neg (.lit 2)) (.lit 3)) (.mul (.inv (.pow (.atom 2) 2)) (.add (.add (.mul (.lit 3) (.mul (.atom 2) (vec97 1).2)) (.mul (.lit 6) (.mul (vec97 0).1 (vec97 0).2))) (.add (.mul (.mul (.lit 5) (.pow (.atom 0) 2)) (.mul (vec97 0).1 (.pow W74 2))) (.mul (.mul (.lit 5) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 3) (vec97 0).1)))))))

noncomputable def part97H2 : Term55 :=
  (.mul (.div (.lit 1) (.lit 3)) (.mul (.inv (.atom 2)) (.add (.add (.mul (.neg (.lit 6)) (.atom 8)) (.mul (.lit 18) (vec97 0).2)) (.add (.mul (.neg (.lit 3)) (.mul (.atom 2) (.atom 4))) (.add (.mul (.lit 10) (.mul (.pow (.atom 0) 2) (.pow W74 2))) (.mul (.mul (.lit 10) (.pow (.atom 0) 2)) (.mul (.atom 2) (.atom 3))))))))

noncomputable def part97H3 : Term55 :=
  (.mul (.div (.lit 1) (.lit 3)) (.mul (.inv (.atom 2)) (.add (.add (.mul (.neg (.lit 6)) (.atom 8)) (.mul (.lit 18) (vec97 0).2)) (.add (.mul (.neg (.lit 3)) (.mul (.atom 2) (.atom 4))) (.add (.mul (.lit 10) (.mul (.pow (.atom 0) 2) (.pow W74 2))) (.mul (.mul (.lit 10) (.pow (.atom 0) 2)) (.mul (.atom 2) (.atom 3))))))))

noncomputable def part97H4 : Term55 :=
  (.mul (.lit 5) W74)

noncomputable def rest97H : Term55 :=
  (.add (.add (.mul part97H0 (pair97 false 0 0)) (.mul part97H1 (pair97 false 0 1))) (.add (.mul part97H2 (pair97 false 0 2)) (.add (.mul part97H3 (pair97 false 1 1)) (.mul part97H4 (pair97 true 0 2)))))

end QSR.Integration.Ord.AxisField.Lower
