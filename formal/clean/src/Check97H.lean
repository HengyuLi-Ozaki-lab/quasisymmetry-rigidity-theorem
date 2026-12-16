import Data97H
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000000
set_option maxRecDepth 250000

theorem test97H0 : check81 0 3 (runCode part97H0) = true := by decide +kernel

theorem test97H1 : check81 0 2 (runCode part97H1) = true := by decide +kernel

theorem test97H2 : check81 0 1 (runCode part97H2) = true := by decide +kernel

theorem test97H3 : check81 0 1 (runCode part97H3) = true := by decide +kernel

theorem test97H4 : check81 0 1 (runCode part97H4) = true := by decide +kernel

theorem test97H : check81 4 2 (runCode (.sub (.sub H81 face97H) rest97H)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
