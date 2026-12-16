import Codes65
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

set_option maxHeartbeats 2000000000
set_option maxRecDepth 140000

theorem tested65g2 : check65 8 (runCode (grow65 2)) (.lit 1) goal11_65 = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Fast
