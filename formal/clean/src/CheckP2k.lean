import JointCases150
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

set_option maxHeartbeats 3000000000
theorem checkP2k : check70 5 2 2 (runCode remP2j) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
