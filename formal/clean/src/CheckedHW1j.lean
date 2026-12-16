import FormsHW1j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3400000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

theorem checkedHW1j : check138 2 0 gapHW1j = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower