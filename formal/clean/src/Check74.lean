import Data74
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 1800000000
set_option maxRecDepth 130000
theorem rowP74 : check74 true (runCode diffP74) = true := by decide +kernel
theorem rowH74 : check74 false (runCode diffH74) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
