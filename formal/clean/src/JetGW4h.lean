import RowsW4h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Face4h
open Drift4d

theorem jetG : exact133 (check3 (up lowF) lowG cutG) = true := by decide +kernel
theorem goodF : good131 lowF = true := by decide +kernel
end Face4h
end QSR.Integration.Ord.AxisField.Lower
