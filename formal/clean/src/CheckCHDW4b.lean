import ModelsW4b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem checkedC0W4b : check138 2 1 testC0W4b = true := by decide +kernel
theorem checkedH0W4b : check138 2 1 testH0W4b = true := by decide +kernel
theorem checkedD0W4b : check138 2 1 testD0W4b = true := by decide +kernel
theorem checkedC1W4b : check138 2 1 testC1W4b = true := by decide +kernel
theorem checkedH1W4b : check138 2 1 testH1W4b = true := by decide +kernel
theorem checkedD1W4b : check138 2 1 testD1W4b = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
