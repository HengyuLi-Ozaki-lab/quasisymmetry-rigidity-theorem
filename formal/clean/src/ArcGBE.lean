import BodyGBE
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
noncomputable def obG : Form65 :=
    (.mul (powHW1j (.atom 2) 2) (.mul (.atom 14) (.add (.mul (.mul (.lit (-1769472)) (.atom 0)) (.mul (powHW1j (.atom 2) 3) (.atom 13)))
    (.mul (.atom 14) (.add (.add (.mul (.lit (-1728)) (.atom 12))
    (.mul (.lit (-1152)) (.atom 11)))
    (.mul (powHW1j (.atom 2) 2) (.mul (.atom 13) (.mul (.atom 14) (.add (.add (.mul (.lit (-18432)) (.atom 14))
    (.mul (.lit (239616)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (-147456)) (.atom 4))
    (.mul (.lit (36864)) (.atom 5)))))))))))))


theorem arcCheckG : proved arcG obG=true := by decide +kernel

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
