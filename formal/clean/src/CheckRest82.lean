import Face82
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

set_option maxHeartbeats 4000000000
set_option maxRecDepth 225000
theorem support82P0 : check82 4 2 (runCode rem82P0) = true := by decide +kernel
theorem support82P1 : check82 4 3 (runCode rem82P1) = true := by decide +kernel
theorem support82P2 : check82 4 4 (runCode rem82P2) = true := by decide +kernel
theorem support82H0 : check82 4 3 (runCode rem82H0) = true := by decide +kernel
theorem support82G0 : check82 4 4 (runCode rem82G0) = true := by decide +kernel
theorem support82G1 : check82 4 5 (runCode rem82G1) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
