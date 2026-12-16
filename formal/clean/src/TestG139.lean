import Forms139
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem testG139 : check138 1 1 cmpG139 = true := by decide +kernel
theorem okG139 : smallSlots133 gapG139 = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
