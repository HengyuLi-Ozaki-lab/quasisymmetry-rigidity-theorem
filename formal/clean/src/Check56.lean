import Weights56
import LeftNodes55
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

open Lower.Left
set_option maxHeartbeats 1600000000
set_option maxRecDepth 120000

noncomputable def remainder56 : Term55 :=
  .sub (.sub (hStar56 L376 L1227) (.der angular56)) head56

theorem y_support : small56 3 4 2 1 (runCode remainder56) = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Fast
