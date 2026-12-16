import Data76
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 2400000000
set_option maxRecDepth 160000
theorem checkP76 : check70 (2*3) 6 6 (runCode remP76) = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Lower
