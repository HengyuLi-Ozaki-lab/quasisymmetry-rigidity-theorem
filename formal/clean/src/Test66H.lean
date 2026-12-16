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

theorem pass66H0 : row66H0.check = true := by
  decide +kernel

theorem pass66H1 : row66H1.check = true := by
  decide +kernel

theorem pass66H2 : row66H2.check = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Fast
