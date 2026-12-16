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

theorem tested65g1 : check65 7 (runCode (grow65 1)) (.lit 1) goal10_65 = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Fast
