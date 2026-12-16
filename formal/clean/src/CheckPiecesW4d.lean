import PiecesW4d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

theorem matchF : exact133 (sub corrF pureF) = true := by decide +kernel
theorem matchX : exact133 (sub corrX pureX) = true := by decide +kernel
theorem matchZ : exact133 (sub corrZ pureZ) = true := by decide +kernel
theorem matchP : exact133 (sub corrP pureP) = true := by decide +kernel

end Drift4d
end QSR.Integration.Ord.AxisField.Lower
