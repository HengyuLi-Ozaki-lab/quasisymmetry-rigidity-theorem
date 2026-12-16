import TopGW2
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000

set_option maxHeartbeats 3200000000
set_option maxRecDepth 190000
theorem checkGW2 : check70 8 6 4 (runCode remGW2) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
