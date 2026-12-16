import SupportN1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
def remGN1 : Term55 :=
  .add (.sub remGW1k (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.atom 4)) X74) pW1k.der))
    (.mul (.mul (.mul (.lit 4) (.pow (.inv (.atom 0)) 2)) symV76) (.mul (.lit 6) HP74))
set_option maxHeartbeats 3500000000 in
theorem certGN1 : checkN1 6 6 4 (runCode remGN1)=true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
