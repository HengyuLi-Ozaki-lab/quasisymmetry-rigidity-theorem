import Code63_2
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16000000
set_option maxRecDepth 9000

set_option maxHeartbeats 2000000000
set_option maxRecDepth 140000
theorem support63_2 :
    small63 6 10 6 9 (runCode (.sub actual63_2 head63_2)) = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Fast
