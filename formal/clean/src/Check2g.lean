import Data2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
set_option maxHeartbeats 3000000000
set_option maxRecDepth 170000

theorem checkP2g : check70 4 3 2 (runCode remP2g) = true := by decide +kernel

theorem checkH2g : check70 6 4 3 (runCode remH2g) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
