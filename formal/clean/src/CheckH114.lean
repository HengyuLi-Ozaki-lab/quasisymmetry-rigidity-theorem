import Shift114
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000000
set_option maxRecDepth 240000

noncomputable def xH114 : Term55 :=
  (.add (.add (.add (.mul (.neg (.lit 1)) (.atom 8)) (.mul (.div (.neg (.lit 1)) (.lit 2)) (.mul (.atom 2) (.atom 4)))) (.add (.mul (.div (.lit 35) (.lit 3)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.pow (.atom 2) 2))) (.mul (.mul (.neg (.lit 12)) (.atom 6)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.pow (.atom 2) 2))))) (.add (.add (.mul (.mul (.div (.neg (.lit 3)) (.lit 2)) (.pow (.inv (.pow (.atom 0) 2)) 2)) (.mul (.pow (.atom 2) 2) (.pow (.atom 4) 2))) (.mul (.mul (.lit 3) (.atom 3)) (.mul (.atom 4) (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.pow (.atom 2) 2))))) (.add (.mul (.mul (.lit 6) (.atom 2)) (.mul (.atom 3) (.mul (.atom 8) (.pow (.inv (.pow (.atom 0) 2)) 1)))) (.mul (.mul (.lit 9) (.atom 2)) (.mul (.atom 7) (.mul W74 (.pow (.inv (.pow (.atom 0) 2)) 1)))))))

noncomputable def yH114 : Term55 :=
  (.add (.mul (.atom 2) W74) (.add (.mul (.mul (.lit 9) (.atom 7)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 2) (.pow (.atom 2) 2))) (.mul (.mul (.div (.lit 3) (.lit 2)) (.atom 2)) (.mul W74 (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.pow (.atom 4) 2))))))

noncomputable def linH114 : Term55 :=
  .mul (.pow (.atom 0) 2) (.add (.mul xH114 (vec97 1).1) (.mul yH114 (vec97 1).2))

noncomputable def qH114_0 : Term55 :=
  (.mul (.div (.lit 3) (.lit 2)) (.mul (vec97 1).1 (.pow (.inv (.pow (.atom 0) 2)) 1)))

noncomputable def qH114_1 : Term55 :=
  (.add (.add (.mul (.lit 3) (.atom 7)) (.mul (.div (.neg (.lit 17)) (.lit 2)) (.mul (.atom 4) W74))) (.add (.mul (.div (.lit 56) (.lit 3)) (.mul (vec97 0).1 (.pow (.inv (.pow (.atom 0) 2)) 1))) (.add (.mul (.mul (.neg (.lit 1)) (.atom 8)) (.mul W74 (.inv (.atom 2)))) (.mul (.mul (.div (.lit 191) (.lit 3)) (.atom 2)) (.mul W74 (.pow (.inv (.pow (.atom 0) 2)) 1))))))

noncomputable def qH114_2 : Term55 :=
  (.add (.add (.mul (.neg (.lit 5)) (.pow W74 2)) (.mul (.neg (.lit 1)) (.mul (.atom 8) (.pow (.inv (.pow (.atom 0) 2)) 1)))) (.add (.mul (.neg (.lit 2)) (.mul (.atom 2) (.atom 3))) (.add (.mul (.div (.lit 44) (.lit 3)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 2) (.pow (.atom 2) 2))) (.mul (.mul (.div (.neg (.lit 5)) (.lit 2)) (.atom 2)) (.mul (.atom 4) (.pow (.inv (.pow (.atom 0) 2)) 1))))))

noncomputable def quadH114 : Term55 :=
  (.add (.mul qH114_0 (pair97 false 0 0)) (.add (.mul qH114_1 (pair97 false 0 1)) (.mul qH114_2 (pair97 true 0 1))))

theorem okqH114_0 : check81 4 1 (runCode qH114_0) = true := by decide +kernel

theorem okqH114_1 : check81 4 0 (runCode qH114_1) = true := by decide +kernel

theorem okqH114_2 : check81 4 0 (runCode qH114_2) = true := by decide +kernel

theorem checkH114 :
    check106 8 0 (runCode (.sub (.sub (.sub raw101H (.add face97H diffH101)) rest101H)
      (.add linH114 quadH114))) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
