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
theorem support82B0 : check82 10 4 (runCode rem82B0) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
