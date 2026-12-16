import Terms101
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000000
set_option maxRecDepth 250000

noncomputable def raw101H : Term55 :=
  (.sub H81 (.mul (.add (.mul (.lit 5) (.mul (vec97 0).2 (.inv (.atom 2)))) (.mul (.mul (.div (.lit 5) (.lit 3)) (.pow (.atom 0) 2)) (.mul (.inv (.atom 2)) (.add (.pow W74 2) (.mul (.atom 2) (.atom 3)))))) P81))

noncomputable def part101H0 : Term55 :=
  (.mul (.mul (.div (.lit 7) (.lit 2)) W74) (.mul (vec97 1).2 (.inv (.atom 2))))

noncomputable def part101H1 : Term55 :=
  (.mul (vec97 0).1 (.mul (.inv (.pow (.atom 2) 2)) (.add (.mul (.lit 2) (.atom 8)) (.add (.mul (.lit 6) (vec97 0).2) (.mul (.atom 2) (.atom 4))))))

noncomputable def part101H2 : Term55 :=
  (.mul (.mul (.div (.neg (.lit 1)) (.lit 3)) (.inv (.pow (.atom 0) 2))) (.mul (.inv (.atom 2)) (.add (.mul (.lit 29) (.pow (.atom 2) 2)) (.add (.mul (.lit 6) (.mul (.pow (.atom 0) 2) (.atom 8))) (.mul (.mul (.lit 3) (.pow (.atom 0) 2)) (.mul (.atom 2) (.atom 4)))))))

noncomputable def part101H3 : Term55 :=
  (.mul (.mul (.div (.neg (.lit 1)) (.lit 3)) (.inv (.pow (.atom 0) 2))) (.mul (.inv (.atom 2)) (.add (.mul (.lit 23) (.pow (.atom 2) 2)) (.add (.mul (.lit 6) (.mul (.pow (.atom 0) 2) (.atom 8))) (.mul (.mul (.lit 3) (.pow (.atom 0) 2)) (.mul (.atom 2) (.atom 4)))))))

noncomputable def part101H4 : Term55 :=
  (.pow (.atom 0) 2)

noncomputable def part101H5 : Term55 :=
  (.mul (.lit 5) W74)

noncomputable def rest101H : Term55 :=
  (.add (.add (.mul part101H0 (pair97 false 0 0)) (.add (.mul part101H1 (pair97 false 0 1)) (.mul part101H2 (pair97 false 0 2)))) (.add (.mul part101H3 (pair97 false 1 1)) (.add (.mul part101H4 (pair97 true 0 1)) (.mul part101H5 (pair97 true 0 2)))))

end QSR.Integration.Ord.AxisField.Lower
