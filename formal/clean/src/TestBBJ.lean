import LowBBJ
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
theorem highB : check dblBB 9 0 6 tailB=true := by decide +kernel
theorem orderB : exactBF (jet tailB).base=true := by decide +kernel

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
