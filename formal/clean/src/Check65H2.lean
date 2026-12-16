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

theorem tested65h2 : check65 7 (runCode (hrow65 2)) (.atom 0) goal7_65 = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Fast
