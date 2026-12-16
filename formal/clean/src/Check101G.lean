import Data101G
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000000
set_option maxRecDepth 250000

theorem test101G0 : check81 2 3 (runCode part101G0) = true := by decide +kernel

theorem test101G1 : check81 2 2 (runCode part101G1) = true := by decide +kernel

theorem test101G2 : check81 2 1 (runCode part101G2) = true := by decide +kernel

theorem test101G3 : check81 2 0 (runCode part101G3) = true := by decide +kernel

theorem test101G4 : check81 2 1 (runCode part101G4) = true := by decide +kernel

theorem test101G5 : check81 2 0 (runCode part101G5) = true := by decide +kernel

theorem test101G6 : check81 2 2 (runCode part101G6) = true := by decide +kernel

theorem test101G7 : check81 2 1 (runCode part101G7) = true := by decide +kernel

theorem test101G8 : check81 2 0 (runCode part101G8) = true := by decide +kernel

theorem test101G9 : check81 2 0 (runCode part101G9) = true := by decide +kernel

theorem test101G : check81 6 2 (runCode (.sub (.sub raw101G (.add face97G diffG101)) rest101G)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
