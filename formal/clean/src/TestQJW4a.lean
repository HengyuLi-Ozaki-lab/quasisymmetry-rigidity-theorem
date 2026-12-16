import FormsW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem testQW4a : check138 2 1 cmpQW4a = true := by decide +kernel
theorem testJW4a : check138 2 1 cmpJW4a = true := by decide +kernel
theorem goodJW4a : good131 outQW4a = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
