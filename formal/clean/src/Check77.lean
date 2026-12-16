import Data77
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 3000000000
set_option maxRecDepth 160000
theorem p_ok77 : check77 4 2 (runCode remP77) = true := by decide +kernel
theorem d_ok77 : check77 4 3 (runCode remD77) = true := by decide +kernel
theorem g_ok77 : check77 2 4 (runCode remG77) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
