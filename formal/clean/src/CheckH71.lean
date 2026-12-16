import Data71
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000


set_option maxHeartbeats 2200000000
set_option maxRecDepth 150000

theorem lowH71 : check71 true 8 4 (runCode (.sub originalH59 principalH71)) = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Lower
