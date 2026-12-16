import RawW4h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Face4h
open Drift4d

theorem okX : exact133 (cube velX lowX errX) = true := by decide +kernel
theorem okZ : exact133 (cube velZ lowZ errZ) = true := by decide +kernel
theorem okP : exact133 (cube velP lowP errP) = true := by decide +kernel
theorem okE : exact133 (cube (diff131 drive131 e) lowE errE) = true := by decide +kernel
theorem okA : exact133 (cube (drive131 9) lowA errA) = true := by decide +kernel
theorem okD : exact133 (cube (drive131 10) lowD errD) = true := by decide +kernel
theorem okW : exact133 (cube (drive131 11) lowW errW) = true := by decide +kernel
theorem okF : exact133 (cube obs lowF errF) = true := by decide +kernel

end Face4h
end QSR.Integration.Ord.AxisField.Lower
