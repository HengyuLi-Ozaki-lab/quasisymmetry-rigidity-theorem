import Face86
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000
theorem support86P0 : check86 2 2 (runCode (rem86 2 P81 face86P0)) = true := by decide +kernel
theorem support86P1 : check86 2 3 (runCode (rem86 2 P81.der face86P1)) = true := by decide +kernel
theorem support86P2 : check86 2 4 (runCode (rem86 2 P81.der.der face86P2)) = true := by decide +kernel
theorem support86P3 : check86 2 5 (runCode (rem86 2 P81.der.der.der face86P3)) = true := by decide +kernel
theorem support86H0 : check86 2 3 (runCode (rem86 2 H81 face86H0)) = true := by decide +kernel
theorem support86H1 : check86 2 4 (runCode (rem86 2 H81.der face86H1)) = true := by decide +kernel
theorem support86H2 : check86 2 5 (runCode (rem86 2 H81.der.der face86H2)) = true := by decide +kernel
theorem support86G0 : check86 2 4 (runCode (rem86 2 G81 face86G0)) = true := by decide +kernel
theorem support86G1 : check86 2 5 (runCode (rem86 2 G81.der face86G1)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
