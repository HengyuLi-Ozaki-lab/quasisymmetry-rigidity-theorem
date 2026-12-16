import DataG2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 250000000
set_option maxRecDepth 85000

set_option maxHeartbeats 3000000000
set_option maxRecDepth 170000

theorem checkG2g : check70 8 5 4 (runCode remG2g) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
