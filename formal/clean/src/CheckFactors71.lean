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

theorem budgetU71 : check71 false 2 1 (runCode u71) = true := by
  decide +kernel

theorem budgetC71 : check71 false 4 2 (runCode c71) = true := by
  decide +kernel

theorem budgetD71 : check71 false 10 4 (runCode principalD71) = true := by
  decide +kernel

theorem budgetY71 : check71 false 12 5 (runCode principalY71) = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Lower
