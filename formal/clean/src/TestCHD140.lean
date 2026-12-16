import Forms140
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem testC140 : check138 2 0 cmpC140 = true := by decide +kernel
theorem testH140 : check138 2 0 cmpH140 = true := by decide +kernel
theorem testD140 : check138 2 0 cmpD140 = true := by decide +kernel
theorem goodD140 : good131 linC140 = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
