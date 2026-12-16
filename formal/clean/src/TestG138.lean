import Forms138
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem testG138 : check138 1 2 cmpG138 = true := by decide +kernel
theorem okG138 : smallSlots133 gapG138 = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
