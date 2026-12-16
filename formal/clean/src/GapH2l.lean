import FormsH2l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

set_option maxHeartbeats 4000000000
theorem gapH2l_checked : check138 3 0 gapH2l = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
