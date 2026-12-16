import CenterW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem signedL0W4a : check138 2 1 testFaceL0W4a = true := by decide +kernel
theorem signedY0W4a : check138 2 1 testFaceY0W4a = true := by decide +kernel
theorem signedL1W4a : check138 2 1 testFaceL1W4a = true := by decide +kernel
theorem signedY1W4a : check138 2 1 testFaceY1W4a = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
