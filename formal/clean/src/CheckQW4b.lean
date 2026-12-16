import ModelsW4b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem checkedQ0W4b : check138 2 1 testQ0W4b = true := by decide +kernel
theorem checkedQ1W4b : check138 2 1 testQ1W4b = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
