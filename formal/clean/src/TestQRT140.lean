import Forms140
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem testQ140 : check138 2 0 syzQ140 = true := by decide +kernel
theorem testR140 : check138 2 0 syzR140 = true := by decide +kernel
theorem testT140 : check138 2 0 syzT140 = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
