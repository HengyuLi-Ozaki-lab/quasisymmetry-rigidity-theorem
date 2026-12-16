import Data66
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option maxHeartbeats 2000000000
set_option maxRecDepth 140000

theorem pass66P0 : row66P0.check = true := by
  decide +kernel

theorem pass66P1 : row66P1.check = true := by
  decide +kernel

theorem pass66P2 : row66P2.check = true := by
  decide +kernel

theorem pass66P3 : row66P3.check = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Fast
