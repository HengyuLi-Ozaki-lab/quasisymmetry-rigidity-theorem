import FormsW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem testRW4a : check138 2 1 cmpRW4a = true := by decide +kernel
theorem testKW4a : check138 2 1 cmpKW4a = true := by decide +kernel
theorem goodKW4a : good131 outRW4a = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
