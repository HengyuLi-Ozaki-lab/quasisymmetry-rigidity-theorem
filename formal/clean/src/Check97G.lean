import Data97G
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000000
set_option maxRecDepth 250000

theorem test97G0 : check81 0 4 (runCode part97G0) = true := by decide +kernel

theorem test97G1 : check81 0 3 (runCode part97G1) = true := by decide +kernel

theorem test97G2 : check81 0 2 (runCode part97G2) = true := by decide +kernel

theorem test97G3 : check81 0 1 (runCode part97G3) = true := by decide +kernel

theorem test97G4 : check81 0 2 (runCode part97G4) = true := by decide +kernel

theorem test97G5 : check81 0 1 (runCode part97G5) = true := by decide +kernel

theorem test97G6 : check81 0 3 (runCode part97G6) = true := by decide +kernel

theorem test97G7 : check81 0 2 (runCode part97G7) = true := by decide +kernel

theorem test97G8 : check81 0 1 (runCode part97G8) = true := by decide +kernel

theorem test97G9 : check81 0 1 (runCode part97G9) = true := by decide +kernel

theorem test97G : check81 4 3 (runCode (.sub (.sub G81 face97G) rest97G)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
