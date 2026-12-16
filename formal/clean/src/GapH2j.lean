import FormsH2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

set_option maxHeartbeats 4000000000
theorem gapH2j_checked : check138 2 0 gapH2j = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
