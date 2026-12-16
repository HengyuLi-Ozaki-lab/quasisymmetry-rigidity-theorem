import SixRowsAS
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
set_option maxHeartbeats 4200000000
set_option maxRecDepth 195000
noncomputable def cutP : Form65 :=
    (subHW1j (mapForm substJet deepRawP) (.mul (.lit 2) (.mul factorP combo6P)))

theorem testSixP : check wt 9 1 4 cutP=true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.OriginAS
