import Forms139
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem testC139 : check138 1 1 cmpC139 = true := by decide +kernel
theorem okC139 : smallSlots133 gapC139 = true := by decide +kernel
theorem testH139 : check138 1 1 cmpH139 = true := by decide +kernel
theorem okH139 : smallSlots133 gapH139 = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
