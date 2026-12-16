import Face89
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000
theorem support89G3 : check89 9 (runCode (rem89 7 24 G81.der.der.der face89G3)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
