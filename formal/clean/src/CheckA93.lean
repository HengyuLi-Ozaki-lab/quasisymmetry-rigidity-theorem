import Face93
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000
theorem support93G0 : check89 5 (runCode (rem89 4 24 G81 face93G0)) = true := by decide +kernel
theorem support93G1 : check89 6 (runCode (rem89 5 48 G81.der face93G1)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
