import Codes58
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000

set_option maxHeartbeats 1800000000
set_option maxRecDepth 120000

theorem support_H5 : small56 4 5 4 7 (runCode rhsH5) = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Fast
