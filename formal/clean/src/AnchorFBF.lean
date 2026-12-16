import AnchorBF
import OctDiffBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
namespace CornerBF
theorem anchorF : exactBF (mapForm (anchor false) res8F)=true := by decide +kernel
theorem baseF : exactBF (mapForm (anchor false) octF)=true := by decide +kernel
end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
