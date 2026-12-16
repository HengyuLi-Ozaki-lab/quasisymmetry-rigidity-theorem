import Codes58
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000

open Lower.Left
noncomputable def pairP63 : Term55 :=
  .add (.mul (.mul (.mul (.lit 8) (.pow (.atom 0) 6)) slope58) (.atom 34))
    (.mul (.mul (.mul (.lit 2) (.pow (.atom 0) 8)) twist58) (.atom 35))

noncomputable def pairH63 : Term55 :=
  .sub (.mul (.mul (.mul (.lit 2) (.pow (.atom 0) 9)) slope58) (.atom 35))
    (.mul (.mul (.mul (.lit 2) (.pow (.atom 0) 5)) twist58) (.atom 34))

noncomputable def formP7 : Term55 :=
  (.add (.add (.add (.add (.add (.mul (.add (.mul (.lit 32) (.lit 1024)) (.lit 832)) (.pow (.atom 17) 8))
    (.neg (.mul (.mul (.mul (.add (.mul (.lit 122) (.lit 1024)) (.lit 832)) (.atom 0)) (.pow (.atom 17) 6)) (.atom 18))))
    (.add (.mul (.mul (.mul (.add (.mul (.lit 142) (.lit 1024)) (.lit 992)) (.pow (.atom 0) 2)) (.pow (.atom 17) 4)) (.pow (.atom 18) 2))
    (.neg (.mul (.mul (.mul (.add (.mul (.lit 52) (.lit 1024)) (.lit 992)) (.pow (.atom 0) 3)) (.pow (.atom 17) 2)) (.pow (.atom 18) 3)))))
    (.add (.add (.mul (.mul (.lit 3120) (.pow (.atom 0) 4)) (.pow (.atom 18) 4))
    (.mul (.mul (.mul (.add (.mul (.lit 35) (.lit 1024)) (.lit 960)) (.pow (.atom 0) 2)) (.pow (.atom 17) 5)) (.atom 19)))
    (.add (.neg (.mul (.mul (.mul (.mul (.add (.mul (.lit 66) (.lit 1024)) (.lit 256)) (.pow (.atom 0) 3)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 19)))
    (.add (.mul (.mul (.mul (.mul (.add (.mul (.lit 22) (.lit 1024)) (.lit 752)) (.pow (.atom 0) 4)) (.atom 17)) (.pow (.atom 18) 2)) (.atom 19))
    (.mul (.mul (.mul (.add (.mul (.lit 7) (.lit 1024)) (.lit 32)) (.pow (.atom 0) 4)) (.pow (.atom 17) 2)) (.pow (.atom 19) 2))))))
    (.add (.add (.add (.neg (.mul (.mul (.mul (.lit 2160) (.pow (.atom 0) 5)) (.atom 18)) (.pow (.atom 19) 2)))
    (.neg (.mul (.mul (.mul (.add (.mul (.lit 7) (.lit 1024)) (.lit 352)) (.pow (.atom 0) 3)) (.pow (.atom 17) 4)) (.atom 20))))
    (.add (.mul (.mul (.mul (.mul (.add (.mul (.lit 9) (.lit 1024)) (.lit 984)) (.pow (.atom 0) 4)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 20))
    (.neg (.mul (.mul (.mul (.lit 1520) (.pow (.atom 0) 5)) (.pow (.atom 18) 2)) (.atom 20)))))
    (.add (.add (.neg (.mul (.mul (.mul (.mul (.lit 1840) (.pow (.atom 0) 5)) (.atom 17)) (.atom 19)) (.atom 20)))
    (.mul (.mul (.lit 80) (.pow (.atom 0) 6)) (.pow (.atom 20) 2)))
    (.add (.mul (.mul (.mul (.lit 1120) (.pow (.atom 0) 4)) (.pow (.atom 17) 3)) (.atom 21))
    (.add (.neg (.mul (.mul (.mul (.mul (.lit 976) (.pow (.atom 0) 5)) (.atom 17)) (.atom 18)) (.atom 21)))
    (.mul (.mul (.mul (.lit 120) (.pow (.atom 0) 6)) (.atom 19)) (.atom 21)))))))
    (.add (.add (.add (.add (.neg (.mul (.mul (.mul (.lit 120) (.pow (.atom 0) 5)) (.pow (.atom 17) 2)) (.atom 22)))
    (.mul (.mul (.mul (.lit 48) (.pow (.atom 0) 6)) (.atom 18)) (.atom 22)))
    (.add (.mul (.mul (.mul (.lit 432) (.pow (.atom 0) 8)) (.pow (.atom 17) 4)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.lit 2784) (.pow (.atom 0) 9)) (.pow (.atom 17) 2)) (.atom 18)) (.pow (.atom 24) 2))))
    (.add (.add (.mul (.mul (.mul (.lit 744) (.pow (.atom 0) 10)) (.pow (.atom 18) 2)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.lit 1056) (.pow (.atom 0) 10)) (.atom 17)) (.atom 19)) (.pow (.atom 24) 2)))
    (.add (.mul (.mul (.mul (.lit 104) (.pow (.atom 0) 11)) (.atom 20)) (.pow (.atom 24) 2))
    (.add (.mul (.mul (.mul (.mul (.lit 2064) (.pow (.atom 0) 9)) (.pow (.atom 17) 3)) (.atom 24)) (.atom 25))
    (.mul (.mul (.mul (.mul (.mul (.lit 3288) (.pow (.atom 0) 10)) (.atom 17)) (.atom 18)) (.atom 24)) (.atom 25))))))
    (.add (.add (.add (.mul (.mul (.mul (.mul (.lit 408) (.pow (.atom 0) 11)) (.atom 19)) (.atom 24)) (.atom 25))
    (.mul (.mul (.mul (.lit 888) (.pow (.atom 0) 10)) (.pow (.atom 17) 2)) (.pow (.atom 25) 2)))
    (.add (.mul (.mul (.mul (.lit 312) (.pow (.atom 0) 11)) (.atom 18)) (.pow (.atom 25) 2))
    (.add (.mul (.mul (.mul (.mul (.lit 1184) (.pow (.atom 0) 10)) (.pow (.atom 17) 2)) (.atom 24)) (.atom 26))
    (.mul (.mul (.mul (.mul (.lit 416) (.pow (.atom 0) 11)) (.atom 18)) (.atom 24)) (.atom 26)))))
    (.add (.add (.mul (.mul (.mul (.mul (.lit 440) (.pow (.atom 0) 11)) (.atom 17)) (.atom 25)) (.atom 26))
    (.mul (.mul (.lit 20) (.pow (.atom 0) 12)) (.pow (.atom 26) 2)))
    (.add (.mul (.mul (.mul (.mul (.lit 220) (.pow (.atom 0) 11)) (.atom 17)) (.atom 24)) (.atom 27))
    (.add (.mul (.mul (.mul (.lit 30) (.pow (.atom 0) 12)) (.atom 25)) (.atom 27))
    (.mul (.mul (.mul (.lit 12) (.pow (.atom 0) 12)) (.atom 24)) (.atom 28))))))))

noncomputable def rhsP7 : Term55 :=
  .sub (.sub (.mul (.pow (.atom 0) 8) (.mul (.atom 2) (.der (.der (.der (.der L376)))))) (pairP63)) formP7

noncomputable def formH7 : Term55 :=
  (.add (.add (.add (.add (.neg (.mul (.mul (.mul (.lit 1008) (.pow (.atom 0) 4)) (.pow (.atom 17) 6)) (.atom 24)))
    (.add (.mul (.mul (.mul (.mul (.lit 3648) (.pow (.atom 0) 5)) (.pow (.atom 17) 4)) (.atom 18)) (.atom 24))
    (.neg (.mul (.mul (.mul (.mul (.lit 3576) (.pow (.atom 0) 6)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.atom 24)))))
    (.add (.add (.mul (.mul (.mul (.lit 624) (.pow (.atom 0) 7)) (.pow (.atom 18) 3)) (.atom 24))
    (.neg (.mul (.mul (.mul (.mul (.lit 1296) (.pow (.atom 0) 6)) (.pow (.atom 17) 3)) (.atom 19)) (.atom 24))))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 1872) (.pow (.atom 0) 7)) (.atom 17)) (.atom 18)) (.atom 19)) (.atom 24))
    (.mul (.mul (.mul (.lit 64) (.pow (.atom 0) 8)) (.pow (.atom 19) 2)) (.atom 24)))))
    (.add (.add (.add (.mul (.mul (.mul (.mul (.lit 312) (.pow (.atom 0) 7)) (.pow (.atom 17) 2)) (.atom 20)) (.atom 24))
    (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 0) 8)) (.atom 18)) (.atom 20)) (.atom 24)))
    (.add (.neg (.mul (.mul (.mul (.lit 8) (.pow (.atom 0) 9)) (.atom 22)) (.atom 24)))
    (.neg (.mul (.mul (.mul (.lit 564) (.pow (.atom 0) 12)) (.pow (.atom 17) 2)) (.pow (.atom 24) 3)))))
    (.add (.add (.neg (.mul (.mul (.mul (.lit 132) (.pow (.atom 0) 13)) (.atom 18)) (.pow (.atom 24) 3)))
    (.mul (.mul (.mul (.lit 384) (.pow (.atom 0) 5)) (.pow (.atom 17) 5)) (.atom 25)))
    (.add (.neg (.mul (.mul (.mul (.mul (.lit 1152) (.pow (.atom 0) 6)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 25)))
    (.mul (.mul (.mul (.mul (.lit 768) (.pow (.atom 0) 7)) (.atom 17)) (.pow (.atom 18) 2)) (.atom 25))))))
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit 384) (.pow (.atom 0) 7)) (.pow (.atom 17) 2)) (.atom 19)) (.atom 25))
    (.mul (.mul (.mul (.mul (.lit 332) (.pow (.atom 0) 8)) (.atom 18)) (.atom 19)) (.atom 25)))
    (.add (.mul (.mul (.mul (.mul (.lit 94) (.pow (.atom 0) 8)) (.atom 17)) (.atom 20)) (.atom 25))
    (.neg (.mul (.mul (.mul (.lit 10) (.pow (.atom 0) 9)) (.atom 21)) (.atom 25)))))
    (.add (.add (.neg (.mul (.mul (.mul (.mul (.lit 396) (.pow (.atom 0) 13)) (.atom 17)) (.pow (.atom 24) 2)) (.atom 25)))
    (.neg (.mul (.mul (.mul (.lit 36) (.pow (.atom 0) 14)) (.atom 24)) (.pow (.atom 25) 2))))
    (.add (.neg (.mul (.mul (.mul (.lit 88) (.pow (.atom 0) 6)) (.pow (.atom 17) 4)) (.atom 26)))
    (.mul (.mul (.mul (.mul (.lit 200) (.pow (.atom 0) 7)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 26)))))
    (.add (.add (.add (.mul (.mul (.mul (.lit 184) (.pow (.atom 0) 8)) (.pow (.atom 18) 2)) (.atom 26))
    (.mul (.mul (.mul (.mul (.lit 184) (.pow (.atom 0) 8)) (.atom 17)) (.atom 19)) (.atom 26)))
    (.add (.neg (.mul (.mul (.mul (.lit 26) (.pow (.atom 0) 14)) (.pow (.atom 24) 2)) (.atom 26)))
    (.mul (.mul (.mul (.lit 12) (.pow (.atom 0) 7)) (.pow (.atom 17) 3)) (.atom 27))))
    (.add (.add (.mul (.mul (.mul (.mul (.lit 138) (.pow (.atom 0) 8)) (.atom 17)) (.atom 18)) (.atom 27))
    (.mul (.mul (.mul (.lit 10) (.pow (.atom 0) 9)) (.atom 19)) (.atom 27)))
    (.add (.mul (.mul (.mul (.lit 20) (.pow (.atom 0) 8)) (.pow (.atom 17) 2)) (.atom 28))
    (.mul (.mul (.mul (.lit 8) (.pow (.atom 0) 9)) (.atom 18)) (.atom 28)))))))

noncomputable def rhsH7 : Term55 :=
  .sub (.sub (.mul (.pow (.atom 0) 8) (.der (.der (.der (hStar56 L376 L1227))))) (pairH63)) formH7

end QSR.Integration.Ord.AxisField.Fast
