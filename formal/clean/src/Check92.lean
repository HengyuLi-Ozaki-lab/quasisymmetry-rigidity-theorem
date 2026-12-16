import Face92
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000
theorem support92H0 : check89 4 (runCode (rem89 3 12 H81 face92H0)) = true := by decide +kernel
theorem support92H1 : check89 5 (runCode (rem89 4 12 H81.der face92H1)) = true := by decide +kernel
theorem support92H2 : check89 6 (runCode (rem89 5 12 H81.der.der face92H2)) = true := by decide +kernel
theorem support92H3 : check89 7 (runCode (rem89 6 12 H81.der.der.der face92H3)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
