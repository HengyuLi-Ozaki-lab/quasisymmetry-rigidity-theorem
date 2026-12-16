import Shift114
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000000
set_option maxRecDepth 240000

noncomputable def xG114 : Term55 :=
  (.add (.mul (.div (.lit 17) (.lit 3)) (.mul (.atom 2) W74)) (.add (.mul (.mul (.neg (.lit 3)) (.atom 7)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 2) (.pow (.atom 2) 2))) (.mul (.mul (.div (.neg (.lit 1)) (.lit 2)) (.atom 2)) (.mul W74 (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.pow (.atom 4) 2))))))

noncomputable def yG114 : Term55 :=
  (.add (.add (.add (.mul (.atom 2) (.atom 5)) (.mul (.lit 9) (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.pow (.atom 2) 2)))) (.add (.mul (.div (.neg (.lit 7)) (.lit 2)) (.mul (.atom 2) (.atom 4))) (.mul (.mul (.neg (.lit 4)) (.atom 6)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.pow (.atom 2) 2))))) (.add (.add (.mul (.mul (.div (.neg (.lit 1)) (.lit 2)) (.pow (.inv (.pow (.atom 0) 2)) 2)) (.mul (.pow (.atom 2) 2) (.pow (.atom 4) 2))) (.mul (.mul (.atom 3) (.atom 4)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 1) (.pow (.atom 2) 2)))) (.add (.mul (.mul (.lit 2) (.atom 2)) (.mul (.atom 3) (.mul (.atom 8) (.pow (.inv (.pow (.atom 0) 2)) 1)))) (.mul (.mul (.lit 3) (.atom 2)) (.mul (.atom 7) (.mul W74 (.pow (.inv (.pow (.atom 0) 2)) 1)))))))

noncomputable def linG114 : Term55 :=
  .mul (.pow (.atom 0) 2) (.add (.mul xG114 (vec97 2).1) (.mul yG114 (vec97 2).2))

noncomputable def qG114_0 : Term55 :=
  (.mul (.neg (.lit 21)) (.mul (vec97 2).2 (.pow (.inv (.pow (.atom 0) 2)) 1)))

noncomputable def qG114_1 : Term55 :=
  (.mul (.lit 21) (.mul (vec97 1).2 (.pow (.inv (.pow (.atom 0) 2)) 1)))

noncomputable def qG114_2 : Term55 :=
  (.add (.add (.mul (.div (.lit 1) (.lit 2)) (.pow (.atom 4) 2)) (.add (.mul (.div (.neg (.lit 17)) (.lit 3)) (.pow W74 2)) (.mul (.div (.neg (.lit 34)) (.lit 3)) (.mul (.atom 2) (.atom 3))))) (.add (.mul (.div (.lit 41) (.lit 2)) (.mul (.pow (.inv (.pow (.atom 0) 2)) 2) (.pow (.atom 2) 2))) (.add (.mul (.div (.lit 83) (.lit 3)) (.mul (vec97 0).2 (.pow (.inv (.pow (.atom 0) 2)) 1))) (.mul (.mul (.div (.neg (.lit 15)) (.lit 2)) (.atom 2)) (.mul (.atom 4) (.pow (.inv (.pow (.atom 0) 2)) 1))))))

noncomputable def qG114_3 : Term55 :=
  (.add (.mul (.div (.lit 3) (.lit 2)) (.mul (.atom 4) W74)) (.mul (.mul (.div (.neg (.lit 97)) (.lit 3)) (.atom 2)) (.mul W74 (.pow (.inv (.pow (.atom 0) 2)) 1))))

noncomputable def qG114_4 : Term55 :=
  (.add (.add (.mul (.div (.lit 1) (.lit 2)) (.pow (.atom 4) 2)) (.add (.mul (.div (.neg (.lit 25)) (.lit 6)) (.pow W74 2)) (.mul (.lit 26) (.mul (.pow (.inv (.pow (.atom 0) 2)) 2) (.pow (.atom 2) 2))))) (.add (.mul (.div (.neg (.lit 59)) (.lit 6)) (.mul (.atom 2) (.atom 3))) (.add (.mul (.div (.lit 73) (.lit 6)) (.mul (vec97 0).2 (.pow (.inv (.pow (.atom 0) 2)) 1))) (.mul (.mul (.div (.neg (.lit 19)) (.lit 2)) (.atom 2)) (.mul (.atom 4) (.pow (.inv (.pow (.atom 0) 2)) 1))))))

noncomputable def quadG114 : Term55 :=
  (.add (.add (.mul qG114_0 (pair97 false 0 0)) (.mul qG114_1 (pair97 false 0 1))) (.add (.mul qG114_2 (pair97 false 0 2)) (.add (.mul qG114_3 (pair97 true 0 2)) (.mul qG114_4 (pair97 false 1 1)))))

theorem okqG114_0 : check81 4 2 (runCode qG114_0) = true := by decide +kernel

theorem okqG114_1 : check81 4 1 (runCode qG114_1) = true := by decide +kernel

theorem okqG114_2 : check81 4 0 (runCode qG114_2) = true := by decide +kernel

theorem okqG114_3 : check81 4 0 (runCode qG114_3) = true := by decide +kernel

theorem okqG114_4 : check81 4 0 (runCode qG114_4) = true := by decide +kernel

theorem checkG114 :
    check106 8 1 (runCode (.sub (.sub (.sub raw101G (.add face97G diffG101)) rest101G)
      (.add linG114 quadG114))) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
