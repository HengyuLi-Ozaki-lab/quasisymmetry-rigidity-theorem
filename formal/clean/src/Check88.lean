import Row88
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 4000000000
set_option maxRecDepth 225000
theorem support88U : check84 6 6 1 (runCode (.sub P81.der.der.der.der (principal88 true))) = true := by decide +kernel
theorem support88V : check84 6 6 1 (runCode (.sub H81.der.der.der (principal88 false))) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
