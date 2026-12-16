import Data73
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 1800000000
set_option maxRecDepth 130000
theorem identity73 : check73 (runCode (.sub H73 leading73)) = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Lower
