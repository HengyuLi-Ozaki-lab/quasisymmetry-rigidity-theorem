import Forms131
import Valid131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1400000000
set_option maxRecDepth 200000

theorem secondCheck131 : test131 second131 = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
