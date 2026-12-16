import SupportN1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
def mainPN1 : Term55 :=
  let v := symV76
  .mul (.lit 4) (.sub (.add (.mul v.der.der v) (.pow v.der 2)) (.mul (.mul (.mul (.lit 2) v.der) v) X74))
def remPN1 : Term55 := .sub pW1k mainPN1
theorem certPN1 : checkN1 4 4 4 (runCode remPN1)=true := by decide +kernel
theorem certHN1 : checkN1 2 5 6 (runCode remHW1k)=true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
