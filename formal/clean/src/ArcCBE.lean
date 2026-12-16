import BodyCBE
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
noncomputable def obC : Form65 :=
    (.mul (powHW1j (.atom 2) 8) (.mul (powHW1j (.atom 14) 7) (.add (.mul (.mul (.lit (-929524875264)) (.atom 0)) (.mul (powHW1j (.atom 2) 3) (.atom 13)))
    (.mul (.atom 14) (.add (.mul (.lit (1815478272)) (.atom 9))
    (.add (.mul (.lit (-907739136)) (.atom 12))
    (.mul (.mul (.lit (24461180928)) (.atom 1)) (.mul (powHW1j (.atom 2) 2) (.mul (.atom 13) (.atom 14))))))))))


theorem arcCheckC : proved arcC obC=true := by decide +kernel

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
