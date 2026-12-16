import Jets97
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000000
set_option maxRecDepth 250000

noncomputable def face97G : Term55 :=
  .mul (.lit 2) (.add (pair97 false 1 3) (pair97 false 2 2))

noncomputable def part97G0 : Term55 :=
  (.mul (.div (.neg (.lit 1)) (.lit 6)) (.mul (.inv (.pow (.atom 2) 4)) (.add (.add (.mul (.lit 6) (.pow (vec97 0).1 4)) (.add (.mul (.neg (.lit 6)) (.mul (.pow (vec97 0).1 2) (.pow (vec97 0).2 2))) (.mul (.lit 26) (.mul (.pow (.atom 2) 2) (.pow (vec97 1).2 2))))) (.add (.add (.mul (.mul (.lit 24) (vec97 0).2) (.mul (vec97 2).2 (.pow (.atom 2) 2))) (.mul (.mul (.neg (.lit 12)) (.pow (.atom 0) 2)) (.mul (vec97 2).2 (.mul (.pow (.atom 2) 2) (.pow W74 2))))) (.add (.mul (.mul (.lit 6) (.pow (.atom 0) 2)) (.mul (.atom 3) (.mul (vec97 2).2 (.pow (.atom 2) 3)))) (.mul (.mul (.lit 27) (.atom 2)) (.mul (vec97 0).1 (.mul (vec97 0).2 (vec97 1).2))))))))

noncomputable def part97G1 : Term55 :=
  (.mul (.div (.lit 1) (.lit 6)) (.mul (.inv (.pow (.atom 2) 4)) (.add (.add (.add (.mul (.lit 42) (.mul (.atom 2) (.pow (vec97 0).1 3))) (.mul (.mul (.lit 6) (.atom 2)) (.mul (vec97 0).1 (.pow (vec97 0).2 2)))) (.add (.mul (.mul (.lit 86) (vec97 0).2) (.mul (vec97 1).2 (.pow (.atom 2) 2))) (.mul (.mul (.neg (.lit 6)) (.pow (.atom 0) 2)) (.mul (.atom 3) (.mul (vec97 1).2 (.pow (.atom 2) 3)))))) (.add (.add (.mul (.mul (.neg (.lit 6)) (.pow (.atom 0) 2)) (.mul (.atom 8) (.mul W74 (.pow (vec97 0).1 2)))) (.mul (.mul (.lit 3) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 7) (.pow (vec97 0).1 2))))) (.add (.mul (.mul (.lit 12) (.pow (.atom 0) 2)) (.mul (vec97 1).2 (.mul (.pow (.atom 2) 2) (.pow W74 2)))) (.mul (.mul (.lit 3) (.mul (.pow (.atom 0) 2) (.atom 2))) (.mul (.atom 4) (.mul W74 (.pow (vec97 0).1 2)))))))))

noncomputable def part97G2 : Term55 :=
  (.mul (.div (.neg (.lit 1)) (.lit 6)) (.mul (.inv (.pow (.atom 2) 3)) (.add (.add (.mul (.neg (.lit 24)) (.mul (.atom 2) (.pow (vec97 0).2 2))) (.add (.mul (.lit 37) (.mul (.atom 2) (.pow (vec97 0).1 2))) (.mul (.mul (.neg (.lit 12)) (.pow (.atom 0) 2)) (.mul (.atom 8) (.mul W74 (vec97 0).1))))) (.add (.add (.mul (.mul (.neg (.lit 6)) (.pow (.atom 0) 2)) (.mul (.atom 3) (.mul (vec97 0).2 (.pow (.atom 2) 2)))) (.mul (.mul (.lit 6) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 7) (vec97 0).1)))) (.add (.mul (.mul (.lit 12) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (vec97 0).2 (.pow W74 2)))) (.mul (.mul (.neg (.lit 18)) (.mul (.pow (.atom 0) 2) (.atom 2))) (.mul (.atom 4) (.mul W74 (vec97 0).1))))))))

noncomputable def part97G3 : Term55 :=
  (.mul (.div (.lit 1) (.lit 6)) (.mul (.inv (.pow (.atom 2) 2)) (.add (.add (.mul (.lit 28) (.mul (.atom 2) (vec97 0).1)) (.mul (.lit 38) (.mul W74 (.pow (.atom 2) 2)))) (.add (.mul (.mul (.neg (.lit 6)) (.pow (.atom 0) 2)) (.mul (.atom 8) W74)) (.add (.mul (.mul (.lit 3) (.pow (.atom 0) 2)) (.mul (.atom 2) (.atom 7))) (.mul (.mul (.neg (.lit 21)) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 4) W74))))))))

noncomputable def part97G4 : Term55 :=
  (.mul (.div (.neg (.lit 1)) (.lit 6)) (.mul (.inv (.pow (.atom 2) 3)) (.add (.add (.add (.mul (.lit 12) (.mul (.atom 2) (.pow (vec97 0).2 2))) (.mul (.lit 17) (.mul (.atom 2) (.pow (vec97 0).1 2)))) (.add (.mul (.lit 30) (.mul (vec97 1).1 (.pow (.atom 2) 2))) (.mul (.mul (.neg (.lit 18)) (.pow (.atom 0) 2)) (.mul (.atom 8) (.mul W74 (vec97 0).1))))) (.add (.add (.mul (.mul (.neg (.lit 6)) (.pow (.atom 0) 2)) (.mul (.atom 3) (.mul (vec97 0).2 (.pow (.atom 2) 2)))) (.mul (.mul (.lit 9) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 7) (vec97 0).1)))) (.add (.mul (.mul (.lit 12) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (vec97 0).2 (.pow W74 2)))) (.mul (.mul (.neg (.lit 39)) (.mul (.pow (.atom 0) 2) (.atom 2))) (.mul (.atom 4) (.mul W74 (vec97 0).1))))))))

noncomputable def part97G5 : Term55 :=
  (.mul (.div (.lit 1) (.lit 2)) (.mul (.inv (.pow (.atom 2) 2)) (.add (.add (.mul (.lit 4) (.mul (.atom 2) (vec97 0).1)) (.mul (.lit 32) (.mul W74 (.pow (.atom 2) 2)))) (.add (.mul (.mul (.neg (.lit 6)) (.pow (.atom 0) 2)) (.mul (.atom 8) W74)) (.add (.mul (.mul (.lit 3) (.pow (.atom 0) 2)) (.mul (.atom 2) (.atom 7))) (.mul (.mul (.neg (.lit 21)) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 4) W74))))))))

noncomputable def part97G6 : Term55 :=
  (.mul (.div (.lit 1) (.lit 2)) (.mul (.inv (.pow (.atom 2) 3)) (.add (.add (.pow (vec97 0).2 3) (.mul (.lit 4) (.mul (vec97 2).2 (.pow (.atom 2) 2)))) (.add (.mul (.mul (.pow (.atom 0) 2) (.atom 2)) (.mul (.atom 7) (vec97 1).2)) (.add (.mul (.mul (.neg (.lit 2)) (.pow (.atom 0) 2)) (.mul (.atom 8) (.mul W74 (vec97 1).2))) (.mul (.mul (.neg (.lit 7)) (.mul (.pow (.atom 0) 2) (.atom 2))) (.mul (.atom 4) (.mul W74 (vec97 1).2))))))))

noncomputable def part97G7 : Term55 :=
  (.mul (.lit 11) (.mul (vec97 1).2 (.inv (.atom 2))))

noncomputable def part97G8 : Term55 :=
  (.mul (.inv (.atom 2)) (.add (.add (.mul (.lit 4) (vec97 0).2) (.mul (.neg (.lit 1)) (.mul (.atom 2) (.atom 4)))) (.add (.mul (.lit 2) (.mul (.pow (.atom 0) 2) (.pow W74 2))) (.mul (.mul (.neg (.lit 1)) (.pow (.atom 0) 2)) (.mul (.atom 2) (.atom 3))))))

noncomputable def part97G9 : Term55 :=
  (.mul (.inv (.atom 2)) (.add (.mul (.neg (.lit 1)) (.mul (.atom 2) (.atom 4))) (.add (.mul (.lit 2) (.mul (.pow (.atom 0) 2) (.pow W74 2))) (.mul (.mul (.neg (.lit 1)) (.pow (.atom 0) 2)) (.mul (.atom 2) (.atom 3))))))

noncomputable def rest97G : Term55 :=
  (.add (.add (.add (.mul part97G0 (pair97 false 0 0)) (.mul part97G1 (pair97 false 0 1))) (.add (.mul part97G2 (pair97 false 0 2)) (.add (.mul part97G3 (pair97 false 0 3)) (.mul part97G4 (pair97 false 1 1))))) (.add (.add (.mul part97G5 (pair97 false 1 2)) (.mul part97G6 (pair97 true 0 1))) (.add (.mul part97G7 (pair97 true 0 2)) (.add (.mul part97G8 (pair97 true 0 3)) (.mul part97G9 (pair97 true 1 2))))))

end QSR.Integration.Ord.AxisField.Lower
