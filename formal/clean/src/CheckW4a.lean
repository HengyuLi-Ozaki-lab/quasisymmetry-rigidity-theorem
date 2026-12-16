import SolvedW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


theorem checkX0W4a : check138 2 1 jTestX0W4a = true := by decide +kernel
theorem checkV0W4a : check138 2 1 jTestV0W4a = true := by decide +kernel
theorem checkB0W4a : check138 2 1 jTestB0W4a = true := by decide +kernel
theorem checkB1W4a : check138 2 1 jTestB1W4a = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
