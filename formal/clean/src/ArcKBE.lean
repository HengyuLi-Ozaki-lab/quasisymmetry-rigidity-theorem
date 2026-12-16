import BodyKBE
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
noncomputable def obK : Form65 :=
    (.mul (powHW1j (.atom 2) 8) (.mul (powHW1j (.atom 14) 4) (.add (.mul (.lit (98627481501696)) (.mul (powHW1j (.atom 2) 4) (.atom 13)))
    (.mul (.atom 14) (.add (.mul (.atom 0) (.mul (.atom 2) (.add (.mul (.lit (-96315899904)) (.atom 12))
    (.mul (.lit (-64210599936)) (.atom 11)))))
    (.mul (.atom 14) (.add (.mul (powHW1j (.atom 2) 3) (.mul (.atom 13) (.add (.mul (.lit (-2054739197952)) (.atom 5))
    (.add (.mul (.lit (8218956791808)) (.atom 4))
    (.mul (.lit (-97844723712)) (.mul (.atom 0) (.atom 1)))))))
    (.mul (.atom 14) (.add (.add (.mul (.mul (.lit (5838068514816)) (.atom 0)) (.mul (powHW1j (.atom 2) 3) (.atom 13)))
    (.mul (.atom 1) (.add (.mul (.lit (-13138329600)) (.atom 12))
    (.mul (.lit (-8758886400)) (.atom 11)))))
    (.mul (.atom 14) (.add (.add (.mul (.lit (8493465600)) (.atom 9))
    (.add (.mul (.lit (6704529408)) (.atom 12))
    (.mul (.lit (7902461952)) (.atom 11))))
    (.mul (powHW1j (.atom 2) 2) (.mul (.atom 13) (.add (.mul (.atom 1) (.add (.mul (.lit (1821848371200)) (.atom 1))
    (.mul (.atom 0) (.add (.mul (.lit (-1121137459200)) (.atom 4))
    (.mul (.lit (280284364800)) (.atom 5))))))
    (.mul (.atom 14) (.add (.add (.mul (.lit (97561608192)) (.atom 14))
    (.mul (.lit (-1350177914880)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (-195123216384)) (.atom 5))
    (.mul (.lit (780492865536)) (.atom 4))))))))))))))))))))


theorem arcCheckK : proved arcK obK=true := by decide +kernel

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
