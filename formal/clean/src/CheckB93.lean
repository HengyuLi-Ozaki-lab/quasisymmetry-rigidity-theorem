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
theorem support93G2 : check89 7 (runCode (rem89 6 24 G81.der.der face93G2)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
