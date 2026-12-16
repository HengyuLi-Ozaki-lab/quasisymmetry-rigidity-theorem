import Face91
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000
theorem support91P0 : check89 3 (runCode (rem89 2 2 P81 face91P0)) = true := by decide +kernel
theorem support91P1 : check89 4 (runCode (rem89 3 2 P81.der face91P1)) = true := by decide +kernel
theorem support91P2 : check89 5 (runCode (rem89 4 2 P81.der.der face91P2)) = true := by decide +kernel
theorem support91P3 : check89 6 (runCode (rem89 5 2 P81.der.der.der face91P3)) = true := by decide +kernel
theorem support91P4 : check89 7 (runCode (rem89 6 4 P81.der.der.der.der face91P4)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
