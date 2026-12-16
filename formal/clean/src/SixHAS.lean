import SixRowsAS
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
set_option maxHeartbeats 4200000000
set_option maxRecDepth 195000
noncomputable def cutH : Form65 :=
    (subHW1j (mapForm substJet deepRawH) (.mul (.lit 2) (.mul factorH combo6H)))

theorem testSixH : check wt 9 1 4 cutH=true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.OriginAS
