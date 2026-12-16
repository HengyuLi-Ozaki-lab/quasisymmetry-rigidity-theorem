import Data101H
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000000
set_option maxRecDepth 250000

theorem test101H0 : check81 2 2 (runCode part101H0) = true := by decide +kernel

theorem test101H1 : check81 2 1 (runCode part101H1) = true := by decide +kernel

theorem test101H2 : check81 2 0 (runCode part101H2) = true := by decide +kernel

theorem test101H3 : check81 2 0 (runCode part101H3) = true := by decide +kernel

theorem test101H4 : check81 2 1 (runCode part101H4) = true := by decide +kernel

theorem test101H5 : check81 2 0 (runCode part101H5) = true := by decide +kernel

theorem test101H : check81 6 1 (runCode (.sub (.sub raw101H (.add face97H diffH101)) rest101H)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
