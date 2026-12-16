import Code60_0
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16000000
set_option maxRecDepth 9000

set_option maxHeartbeats 2000000000
set_option maxRecDepth 140000
theorem support60_0 :
    small56 6 8 4 9 (runCode (.sub actual60_0 head60_0)) = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Fast
