import Forms138
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem testC138 : check138 1 2 cmpC138 = true := by decide +kernel
theorem okC138 : smallSlots133 gapC138 = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
