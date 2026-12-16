import Face89
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000
theorem support89G0 : check89 6 (runCode (rem89 4 12 G81 face89G0)) = true := by decide +kernel
theorem support89G1 : check89 7 (runCode (rem89 5 12 G81.der face89G1)) = true := by decide +kernel
theorem support89G2 : check89 8 (runCode (rem89 6 24 G81.der.der face89G2)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
