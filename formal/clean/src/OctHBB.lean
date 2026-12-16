import OctRowsBB
import DeepHAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
noncomputable def res8H : Form65 :=
    (subHW1j (.mul (.lit (6)) (mapForm substJet deepRawH)) (.mul (.lit (2)) (.mul factorH combo8H)))

theorem test8H : check wt 9 1 5 res8H=true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.OriginAS
