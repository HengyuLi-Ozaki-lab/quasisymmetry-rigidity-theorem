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

theorem lowA71 : check71 true 6 5 (runCode (.sub (.der originalP59) principalA71)) = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Lower
