import SharpenW4h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Face4h
open Drift4d


theorem verifies : exact133 (sub third comp) = true := by decide +kernel
theorem va : exact133 (sub alpha linearA) = true := by decide +kernel
theorem vb : exact133 (sub beta linearB) = true := by decide +kernel

end Face4h
end QSR.Integration.Ord.AxisField.Lower
