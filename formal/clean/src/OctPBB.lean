import OctRowsBB
import DeepPAS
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
noncomputable def res8P : Form65 :=
    (subHW1j (.mul (.lit (1)) (mapForm substJet deepRawP)) (.mul (.lit (2)) (.mul factorP combo8P)))

theorem test8P : check wt 9 1 5 res8P=true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.OriginAS
