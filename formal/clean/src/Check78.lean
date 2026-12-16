import Data78
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 3200000000
set_option maxRecDepth 160000
theorem p_ok78 : check78 0 2 2 (runCode remP78) = true := by decide +kernel
theorem d_ok78 : check78 0 2 3 (runCode remD78) = true := by decide +kernel
theorem h_ok78 : check78 2 1 3 (runCode remH78) = true := by decide +kernel
theorem g_ok78 : check78 0 2 4 (runCode remG78) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
