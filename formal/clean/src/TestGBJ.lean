import LowGBJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB
theorem highG : check dblBB 9 0 4 tailG=true := by decide +kernel
theorem orderG : exactBF (jet tailG).base=true := by decide +kernel

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
