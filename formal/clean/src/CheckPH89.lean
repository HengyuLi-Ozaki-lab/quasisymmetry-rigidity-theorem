import Face89
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000
theorem support89P0 : check89 4 (runCode (rem89 2 2 P81 face89P0)) = true := by decide +kernel
theorem support89P1 : check89 5 (runCode (rem89 3 2 P81.der face89P1)) = true := by decide +kernel
theorem support89P2 : check89 6 (runCode (rem89 4 2 P81.der.der face89P2)) = true := by decide +kernel
theorem support89P3 : check89 7 (runCode (rem89 5 2 P81.der.der.der face89P3)) = true := by decide +kernel
theorem support89P4 : check89 8 (runCode (rem89 6 4 P81.der.der.der.der face89P4)) = true := by decide +kernel
theorem support89H0 : check89 5 (runCode (rem89 3 1 H81 face89H0)) = true := by decide +kernel
theorem support89H1 : check89 6 (runCode (rem89 4 1 H81.der face89H1)) = true := by decide +kernel
theorem support89H2 : check89 7 (runCode (rem89 5 2 H81.der.der face89H2)) = true := by decide +kernel
theorem support89H3 : check89 8 (runCode (rem89 6 2 H81.der.der.der face89H3)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
