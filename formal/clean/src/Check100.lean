import Pair97
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

noncomputable def outer100 : Term55 :=
  .div (.mul W74 r81.1) (.mul (.lit 2) (.atom 2))

noncomputable def area100 : Term55 := .div (.atom 2) (.pow (.atom 0) 2)

noncomputable def drive100 : Term55 :=
  let D := dot81 r81 r81
  let x := r81.1
  let K := Term55.pow (.atom 0) 2
  let a := Term55.atom 2
  let F := Term55.add D.der.der (.mul (.mul K a) x.der)
  .sub F (.mul (.sub (.div (.mul (.lit 2) x) a) W74) (pair97 false 0 1))

noncomputable def rem100 : Term55 :=
  .sub (.sub (.sub P81 drive100) (.mul outer100 (dot81 r81 r81)))
    (.mul area100 (pair97 true 0 1))

set_option maxHeartbeats 340000000
set_option maxRecDepth 180000
theorem outer_test100 : check81 2 1 (runCode outer100) = true := by decide +kernel
theorem area_test100 : check81 2 0 (runCode area100) = true := by decide +kernel
theorem rem_test100 : check81 6 0 (runCode rem100) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
