import FormsW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem testCW4a : check138 2 1 cmpCW4a = true := by decide +kernel
theorem testHW4a : check138 2 1 cmpHW4a = true := by decide +kernel
theorem testDW4a : check138 2 1 cmpDW4a = true := by decide +kernel
theorem goodDW4a : good131 outCW4a = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
