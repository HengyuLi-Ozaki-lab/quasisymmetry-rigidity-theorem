import Forms140
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem testJ140 : check138 2 0 cmpJ140 = true := by decide +kernel
theorem goodJ140 : good131 obsQ140 = true := by decide +kernel
theorem testK140 : check138 2 0 cmpK140 = true := by decide +kernel
theorem goodK140 : good131 obsR140 = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
