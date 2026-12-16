import Terms101
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000000
set_option maxRecDepth 250000

noncomputable def raw101G : Term55 :=
  (.sub (.sub (.sub G81 (.mul (.add (.mul (.div (.lit 7) (.lit 3)) (.mul (vec97 0).1 (.inv (.atom 2)))) (.mul (.mul (.div (.lit 1) (.lit 4)) (.pow (.atom 0) 2)) (.mul (.inv (.atom 2)) (.add (.atom 7) (.add (.mul (.neg (.lit 7)) (.mul (.atom 4) W74)) (.mul (.mul (.neg (.lit 2)) (.atom 8)) (.mul W74 (.inv (.atom 2))))))))) P81.der)) (.mul (.add (.mul (.neg (.lit 2)) (.mul (vec97 0).2 (.inv (.atom 2)))) (.mul (.mul (.div (.lit 1) (.lit 2)) (.pow (.atom 0) 2)) (.mul (.inv (.atom 2)) (.add (.mul (.neg (.lit 2)) (.pow W74 2)) (.mul (.atom 2) (.atom 3)))))) H81)) (.mul (.mul (.div (.neg (.lit 5)) (.lit 2)) (.mul (vec97 1).1 (.inv (.atom 2)))) P81))

noncomputable def part101G0 : Term55 :=
  (.mul (.div (.neg (.lit 1)) (.lit 2)) (.mul (.inv (.pow (.atom 2) 4)) (.add (.add (.mul (.lit 2) (.pow (vec97 0).1 4)) (.add (.mul (.neg (.lit 2)) (.mul (.pow (vec97 0).1 2) (.pow (vec97 0).2 2))) (.mul (.lit 8) (.mul (.pow (.atom 2) 2) (.pow (vec97 1).2 2))))) (.add (.mul (.mul (.neg (.lit 4)) (.atom 4)) (.mul (vec97 2).2 (.pow (.atom 2) 3))) (.add (.mul (.mul (.lit 16) (vec97 0).2) (.mul (vec97 2).2 (.pow (.atom 2) 2))) (.mul (.mul (.lit 9) (.atom 2)) (.mul (vec97 0).1 (.mul (vec97 0).2 (vec97 1).2))))))))

noncomputable def part101G1 : Term55 :=
  (.mul (.div (.lit 1) (.lit 6)) (.mul (.inv (.pow (.atom 2) 4)) (.add (.add (.add (.mul (.lit 42) (.mul (.atom 2) (.pow (vec97 0).1 3))) (.add (.mul (.mul (.neg (.lit 42)) (.atom 2)) (.mul (vec97 0).1 (.pow (vec97 0).2 2))) (.mul (.mul (.neg (.lit 18)) (.atom 4)) (.mul (vec97 1).2 (.pow (.atom 2) 3))))) (.add (.mul (.mul (.lit 60) (vec97 0).2) (.mul (vec97 1).2 (.pow (.atom 2) 2))) (.add (.mul (.mul (.neg (.lit 20)) (.atom 2)) (.mul (vec97 0).1 (.mul (.pow (.pow (.atom 0) 2) 2) (.pow W74 4)))) (.mul (.mul (.neg (.lit 6)) (.pow (.atom 0) 2)) (.mul (.atom 8) (.mul W74 (.pow (vec97 0).1 2))))))) (.add (.add (.mul (.mul (.lit 3) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 7) (.pow (vec97 0).1 2)))) (.add (.mul (.mul (.lit 10) (vec97 0).1) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.pow (.atom 2) 3) (.pow (.atom 3) 2)))) (.mul (.mul (.neg (.lit 64)) (.mul (.pow (.atom 0) 2) (.atom 2))) (.mul (vec97 0).1 (.mul (vec97 0).2 (.pow W74 2)))))) (.add (.mul (.mul (.neg (.lit 28)) (.mul (.pow (.atom 0) 2) (.atom 3))) (.mul (vec97 0).1 (.mul (vec97 0).2 (.pow (.atom 2) 2)))) (.add (.mul (.mul (.neg (.lit 10)) (.mul (.atom 3) (vec97 0).1)) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.pow (.atom 2) 2) (.pow W74 2)))) (.mul (.mul (.lit 3) (.mul (.pow (.atom 0) 2) (.atom 2))) (.mul (.atom 4) (.mul W74 (.pow (vec97 0).1 2))))))))))

noncomputable def part101G2 : Term55 :=
  (.mul (.div (.neg (.lit 1)) (.lit 6)) (.mul (.inv (.pow (.atom 2) 3)) (.add (.add (.add (.add (.mul (.neg (.lit 96)) (.mul (.atom 2) (.pow (vec97 0).2 2))) (.mul (.neg (.lit 63)) (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 3)))) (.add (.mul (.lit 9) (.mul (.atom 2) (.pow (vec97 0).1 2))) (.mul (.mul (.neg (.lit 20)) (.atom 2)) (.mul (.pow (.pow (.atom 0) 2) 2) (.pow W74 4))))) (.add (.add (.mul (.mul (.lit 10) (.pow (.pow (.atom 0) 2) 2)) (.mul (.pow (.atom 2) 3) (.pow (.atom 3) 2))) (.mul (.mul (.lit 24) (.atom 2)) (.mul (.atom 8) (vec97 0).2))) (.add (.mul (.mul (.lit 30) (.pow (.atom 0) 2)) (.mul (.atom 6) (.pow (.atom 2) 3))) (.add (.mul (.mul (.lit 70) W74) (.mul (vec97 0).1 (.pow (.atom 2) 2))) (.mul (.mul (.lit 72) (.atom 4)) (.mul (vec97 0).2 (.pow (.atom 2) 2))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 64)) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (vec97 0).2 (.pow W74 2)))) (.mul (.mul (.neg (.lit 28)) (.pow (.atom 0) 2)) (.mul (.atom 3) (.mul (vec97 0).2 (.pow (.atom 2) 2))))) (.add (.mul (.mul (.neg (.lit 27)) (.pow (.atom 0) 2)) (.mul (.atom 7) (.mul W74 (.pow (.atom 2) 2)))) (.mul (.mul (.neg (.lit 24)) (.pow (.atom 0) 2)) (.mul (.atom 3) (.mul (.atom 8) (.pow (.atom 2) 2)))))) (.add (.add (.mul (.mul (.neg (.lit 10)) (.atom 3)) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.pow (.atom 2) 2) (.pow W74 2)))) (.mul (.mul (.neg (.lit 6)) (.pow (.atom 0) 2)) (.mul (.atom 8) (.mul W74 (vec97 0).1)))) (.add (.mul (.mul (.neg (.lit 3)) (.pow (.atom 0) 2)) (.mul (.atom 3) (.mul (.atom 4) (.pow (.atom 2) 3)))) (.add (.mul (.mul (.lit 3) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 7) (vec97 0).1))) (.mul (.mul (.lit 3) (.mul (.pow (.atom 0) 2) (.atom 2))) (.mul (.atom 4) (.mul W74 (vec97 0).1))))))))))

noncomputable def part101G3 : Term55 :=
  (.mul (.div (.lit 19) (.lit 3)) W74)

noncomputable def part101G4 : Term55 :=
  (.mul (.div (.lit 1) (.lit 6)) (.mul (.inv (.pow (.atom 2) 3)) (.add (.add (.add (.add (.mul (.lit 9) (.mul (.atom 2) (.pow (vec97 0).1 2))) (.mul (.lit 60) (.mul (.atom 2) (.pow (vec97 0).2 2)))) (.add (.mul (.lit 72) (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 3))) (.mul (.mul (.neg (.lit 60)) (.atom 4)) (.mul (vec97 0).2 (.pow (.atom 2) 2))))) (.add (.add (.mul (.mul (.neg (.lit 33)) W74) (.mul (vec97 0).1 (.pow (.atom 2) 2))) (.mul (.mul (.neg (.lit 30)) (.pow (.atom 0) 2)) (.mul (.atom 6) (.pow (.atom 2) 3)))) (.add (.mul (.mul (.neg (.lit 24)) (.atom 2)) (.mul (.atom 8) (vec97 0).2)) (.add (.mul (.mul (.neg (.lit 10)) (.pow (.pow (.atom 0) 2) 2)) (.mul (.pow (.atom 2) 3) (.pow (.atom 3) 2))) (.mul (.mul (.lit 20) (.atom 2)) (.mul (.pow (.pow (.atom 0) 2) 2) (.pow W74 4))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 3)) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (.atom 7) (vec97 0).1))) (.mul (.mul (.lit 3) (.pow (.atom 0) 2)) (.mul (.atom 3) (.mul (.atom 4) (.pow (.atom 2) 3))))) (.add (.mul (.mul (.lit 6) (.pow (.atom 0) 2)) (.mul (.atom 8) (.mul W74 (vec97 0).1))) (.mul (.mul (.lit 10) (.atom 3)) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.pow (.atom 2) 2) (.pow W74 2)))))) (.add (.add (.mul (.mul (.lit 24) (.pow (.atom 0) 2)) (.mul (.atom 3) (.mul (.atom 8) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 27) (.pow (.atom 0) 2)) (.mul (.atom 7) (.mul W74 (.pow (.atom 2) 2))))) (.add (.mul (.mul (.lit 28) (.pow (.atom 0) 2)) (.mul (.atom 3) (.mul (vec97 0).2 (.pow (.atom 2) 2)))) (.add (.mul (.mul (.lit 64) (.pow (.atom 0) 2)) (.mul (.atom 2) (.mul (vec97 0).2 (.pow W74 2)))) (.mul (.mul (.neg (.lit 3)) (.mul (.pow (.atom 0) 2) (.atom 2))) (.mul (.atom 4) (.mul W74 (vec97 0).1))))))))))

noncomputable def part101G5 : Term55 :=
  (.mul (.lit 16) W74)

noncomputable def part101G6 : Term55 :=
  (.mul (.div (.lit 1) (.lit 6)) (.mul (.inv (.pow (.atom 2) 3)) (.add (.mul (.lit 3) (.pow (vec97 0).2 3)) (.mul (.mul (.neg (.lit 46)) W74) (.mul (vec97 1).2 (.pow (.atom 2) 2))))))

noncomputable def part101G7 : Term55 :=
  (.mul (.mul (.lit 3) W74) (.mul (vec97 0).2 (.inv (.atom 2))))

noncomputable def part101G8 : Term55 :=
  (.mul (.inv (.pow (.atom 0) 2)) (.add (.mul (.lit 7) (.atom 2)) (.mul (.neg (.lit 1)) (.mul (.pow (.atom 0) 2) (.atom 4)))))

noncomputable def part101G9 : Term55 :=
  (.mul (.inv (.pow (.atom 0) 2)) (.add (.mul (.lit 8) (.atom 2)) (.mul (.neg (.lit 1)) (.mul (.pow (.atom 0) 2) (.atom 4)))))

noncomputable def rest101G : Term55 :=
  (.add (.add (.add (.mul part101G0 (pair97 false 0 0)) (.mul part101G1 (pair97 false 0 1))) (.add (.mul part101G2 (pair97 false 0 2)) (.add (.mul part101G3 (pair97 false 0 3)) (.mul part101G4 (pair97 false 1 1))))) (.add (.add (.mul part101G5 (pair97 false 1 2)) (.mul part101G6 (pair97 true 0 1))) (.add (.mul part101G7 (pair97 true 0 2)) (.add (.mul part101G8 (pair97 true 0 3)) (.mul part101G9 (pair97 true 1 2))))))

end QSR.Integration.Ord.AxisField.Lower
