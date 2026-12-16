import Face81
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

set_option maxHeartbeats 3500000000
set_option maxRecDepth 210000
theorem check_syn81 : check81 10 4 (runCode rem81) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
