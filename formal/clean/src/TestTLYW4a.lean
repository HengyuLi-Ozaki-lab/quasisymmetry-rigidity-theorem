import FormsW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem testTW4a : check138 2 1 cmpTW4a = true := by decide +kernel
theorem testLW4a : check138 2 1 cmpLW4a = true := by decide +kernel
theorem testYW4a : check138 2 1 cmpYW4a = true := by decide +kernel
theorem goodYW4a : good131 outLW4a = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
