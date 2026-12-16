import BodyBBE
import JetBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE
noncomputable def obB : Form65 :=
    (.mul (powHW1j (.atom 2) 4) (.mul (powHW1j (.atom 14) 4) (.add (.mul (.lit (6144)) (.atom 9))
    (.mul (.lit (3072)) (.atom 11)))))


theorem arcCheckB : proved arcB obB=true := by decide +kernel

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
