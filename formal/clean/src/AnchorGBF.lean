import OctRowsBB
import DeepGAS
import AnchorBF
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
noncomputable def res8Glocal : Form65 :=
    (subHW1j (.mul (.lit (34992)) (mapForm substJet deepRawG)) (.mul (.lit (2)) (.mul factorG combo8G)))
theorem anchorG : check wt 9 2 5 (mapForm (anchor true) res8Glocal)=true := by decide +kernel
end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
