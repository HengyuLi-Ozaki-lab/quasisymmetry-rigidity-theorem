import FormsW4d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d


theorem okVelX : exact133 (checkVel xi velX (.add ku (.lit 6))) = true := by decide +kernel
theorem okVelP : exact133 (checkVel pc velP ku) = true := by decide +kernel
theorem okVelZ : exact133 checkZ = true := by decide +kernel
theorem goodP : good131 fullP133 = true := by decide +kernel
theorem goodX : good131 xi = true := by decide +kernel
theorem goodZ : good131 zc = true := by decide +kernel
theorem goodPc : good131 pc = true := by decide +kernel

end Drift4d
end QSR.Integration.Ord.AxisField.Lower
