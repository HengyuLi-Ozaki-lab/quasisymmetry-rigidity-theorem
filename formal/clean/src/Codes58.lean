import Weights56
import LeftNodes55
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000

open Lower.Left
noncomputable def slope58 : Term55 :=
  .sub (.atom 17) (.mul (.mul (.atom 2) (.atom 0)) (.atom 1))

noncomputable def twist58 : Term55 :=
  .sub (.mul (.pow (.atom 0) 4) (.add (.add (.atom 23) (.atom 3))
    (.mul (.atom 2) (.pow (.atom 1) 2)))) (.atom 2)

noncomputable def pairP58 (n : ℕ) : Term55 :=
  .add (.mul (.mul (.mul (.lit 8) (.pow (.atom 0) 5)) slope58) (.atom (n+16)))
    (.mul (.mul (.mul (.lit 2) (.pow (.atom 0) 7)) twist58) (.atom (n+22)))

noncomputable def pairH58 (n : ℕ) : Term55 :=
  .sub (.mul (.mul (.mul (.lit 2) (.pow (.atom 0) 8)) slope58) (.atom (n+22)))
    (.mul (.mul (.mul (.lit 2) (.pow (.atom 0) 4)) twist58) (.atom (n+16)))

noncomputable def formP5 : Term55 :=
  (.add (.add (.add (.mul (.mul (.lit 800) (.atom 0)) (.pow (.atom 17) 6))
    (.add (.neg (.mul (.mul (.mul (.lit 2112) (.pow (.atom 0) 2)) (.pow (.atom 17) 4)) (.atom 18)))
    (.mul (.mul (.mul (.lit 1368) (.pow (.atom 0) 3)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2))))
    (.add (.add (.neg (.mul (.mul (.lit 128) (.pow (.atom 0) 4)) (.pow (.atom 18) 3)))
    (.mul (.mul (.mul (.lit 544) (.pow (.atom 0) 3)) (.pow (.atom 17) 3)) (.atom 19)))
    (.add (.neg (.mul (.mul (.mul (.mul (.lit 448) (.pow (.atom 0) 4)) (.atom 17)) (.atom 18)) (.atom 19)))
    (.mul (.mul (.lit 24) (.pow (.atom 0) 5)) (.pow (.atom 19) 2)))))
    (.add (.add (.neg (.mul (.mul (.mul (.lit 88) (.pow (.atom 0) 4)) (.pow (.atom 17) 2)) (.atom 20)))
    (.add (.mul (.mul (.mul (.lit 32) (.pow (.atom 0) 5)) (.atom 18)) (.atom 20))
    (.mul (.mul (.mul (.lit 104) (.pow (.atom 0) 9)) (.pow (.atom 17) 2)) (.pow (.atom 24) 2))))
    (.add (.add (.mul (.mul (.mul (.lit 40) (.pow (.atom 0) 10)) (.atom 18)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.lit 84) (.pow (.atom 0) 10)) (.atom 17)) (.atom 24)) (.atom 25)))
    (.add (.mul (.mul (.lit 6) (.pow (.atom 0) 11)) (.pow (.atom 25) 2))
    (.mul (.mul (.mul (.lit 8) (.pow (.atom 0) 11)) (.atom 24)) (.atom 26))))))

noncomputable def rhsP5 : Term55 :=
  .sub (.sub (.mul (.pow (.atom 0) 7) (.mul (.atom 2) (.der (.der L376)))) (pairP58 5)) formP5

noncomputable def formH5 : Term55 :=
  (.add (.add (.add (.neg (.mul (.mul (.mul (.lit 64) (.pow (.atom 0) 5)) (.pow (.atom 17) 4)) (.atom 24)))
    (.mul (.mul (.mul (.mul (.lit 128) (.pow (.atom 0) 6)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 24)))
    (.add (.mul (.mul (.mul (.lit 28) (.pow (.atom 0) 7)) (.pow (.atom 18) 2)) (.atom 24))
    (.add (.mul (.mul (.mul (.mul (.lit 24) (.pow (.atom 0) 7)) (.atom 17)) (.atom 19)) (.atom 24))
    (.neg (.mul (.mul (.mul (.lit 4) (.pow (.atom 0) 8)) (.atom 20)) (.atom 24))))))
    (.add (.add (.neg (.mul (.mul (.lit 2) (.pow (.atom 0) 13)) (.pow (.atom 24) 3)))
    (.mul (.mul (.mul (.lit 12) (.pow (.atom 0) 6)) (.pow (.atom 17) 3)) (.atom 25)))
    (.add (.mul (.mul (.mul (.mul (.lit 60) (.pow (.atom 0) 7)) (.atom 17)) (.atom 18)) (.atom 25))
    (.add (.mul (.mul (.mul (.lit 16) (.pow (.atom 0) 7)) (.pow (.atom 17) 2)) (.atom 26))
    (.mul (.mul (.mul (.lit 4) (.pow (.atom 0) 8)) (.atom 18)) (.atom 26))))))

noncomputable def rhsH5 : Term55 :=
  .sub (.sub (.mul (.pow (.atom 0) 7) (.der (hStar56 L376 L1227))) (pairH58 5)) formH5

noncomputable def formP6 : Term55 :=
  (.add (.add (.add (.add (.neg (.mul (.lit 4800) (.pow (.atom 17) 7)))
    (.mul (.mul (.mul (.lit 15360) (.atom 0)) (.pow (.atom 17) 5)) (.atom 18)))
    (.add (.neg (.mul (.mul (.mul (.lit 13920) (.pow (.atom 0) 2)) (.pow (.atom 17) 3)) (.pow (.atom 18) 2)))
    (.add (.mul (.mul (.mul (.lit 3120) (.pow (.atom 0) 3)) (.atom 17)) (.pow (.atom 18) 3))
    (.neg (.mul (.mul (.mul (.lit 4288) (.pow (.atom 0) 2)) (.pow (.atom 17) 4)) (.atom 19))))))
    (.add (.add (.mul (.mul (.mul (.mul (.lit 5712) (.pow (.atom 0) 3)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 19))
    (.add (.neg (.mul (.mul (.mul (.lit 832) (.pow (.atom 0) 4)) (.pow (.atom 18) 2)) (.atom 19)))
    (.neg (.mul (.mul (.mul (.lit 496) (.pow (.atom 0) 4)) (.atom 17)) (.pow (.atom 19) 2)))))
    (.add (.mul (.mul (.mul (.lit 808) (.pow (.atom 0) 3)) (.pow (.atom 17) 3)) (.atom 20))
    (.add (.neg (.mul (.mul (.mul (.mul (.lit 688) (.pow (.atom 0) 4)) (.atom 17)) (.atom 18)) (.atom 20)))
    (.mul (.mul (.mul (.lit 80) (.pow (.atom 0) 5)) (.atom 19)) (.atom 20))))))
    (.add (.add (.add (.neg (.mul (.mul (.mul (.lit 104) (.pow (.atom 0) 4)) (.pow (.atom 17) 2)) (.atom 21)))
    (.mul (.mul (.mul (.lit 40) (.pow (.atom 0) 5)) (.atom 18)) (.atom 21)))
    (.add (.mul (.mul (.mul (.lit 312) (.pow (.atom 0) 8)) (.pow (.atom 17) 3)) (.pow (.atom 24) 2))
    (.add (.mul (.mul (.mul (.mul (.lit 516) (.pow (.atom 0) 9)) (.atom 17)) (.atom 18)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.lit 68) (.pow (.atom 0) 10)) (.atom 19)) (.pow (.atom 24) 2)))))
    (.add (.add (.mul (.mul (.mul (.mul (.lit 564) (.pow (.atom 0) 9)) (.pow (.atom 17) 2)) (.atom 24)) (.atom 25))
    (.add (.mul (.mul (.mul (.mul (.lit 204) (.pow (.atom 0) 10)) (.atom 18)) (.atom 24)) (.atom 25))
    (.mul (.mul (.mul (.lit 108) (.pow (.atom 0) 10)) (.atom 17)) (.pow (.atom 25) 2))))
    (.add (.mul (.mul (.mul (.mul (.lit 144) (.pow (.atom 0) 10)) (.atom 17)) (.atom 24)) (.atom 26))
    (.add (.mul (.mul (.mul (.lit 20) (.pow (.atom 0) 11)) (.atom 25)) (.atom 26))
    (.mul (.mul (.mul (.lit 10) (.pow (.atom 0) 11)) (.atom 24)) (.atom 27)))))))

noncomputable def rhsP6 : Term55 :=
  .sub (.sub (.mul (.pow (.atom 0) 7) (.mul (.atom 2) (.der (.der (.der L376))))) (pairP58 6)) formP6

noncomputable def formH6 : Term55 :=
  (.add (.add (.add (.add (.mul (.mul (.mul (.lit 232) (.pow (.atom 0) 4)) (.pow (.atom 17) 5)) (.atom 24))
    (.neg (.mul (.mul (.mul (.mul (.lit 684) (.pow (.atom 0) 5)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 24))))
    (.add (.mul (.mul (.mul (.mul (.lit 440) (.pow (.atom 0) 6)) (.atom 17)) (.pow (.atom 18) 2)) (.atom 24))
    (.mul (.mul (.mul (.mul (.lit 220) (.pow (.atom 0) 6)) (.pow (.atom 17) 2)) (.atom 19)) (.atom 24))))
    (.add (.add (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 0) 7)) (.atom 18)) (.atom 19)) (.atom 24))
    (.mul (.mul (.mul (.mul (.lit 14) (.pow (.atom 0) 7)) (.atom 17)) (.atom 20)) (.atom 24)))
    (.add (.neg (.mul (.mul (.mul (.lit 6) (.pow (.atom 0) 8)) (.atom 21)) (.atom 24)))
    (.add (.neg (.mul (.mul (.mul (.lit 48) (.pow (.atom 0) 12)) (.atom 17)) (.pow (.atom 24) 3)))
    (.neg (.mul (.mul (.mul (.lit 76) (.pow (.atom 0) 5)) (.pow (.atom 17) 4)) (.atom 25)))))))
    (.add (.add (.add (.mul (.mul (.mul (.mul (.lit 164) (.pow (.atom 0) 6)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 25))
    (.mul (.mul (.mul (.lit 88) (.pow (.atom 0) 7)) (.pow (.atom 18) 2)) (.atom 25)))
    (.add (.mul (.mul (.mul (.mul (.lit 84) (.pow (.atom 0) 7)) (.atom 17)) (.atom 19)) (.atom 25))
    (.add (.neg (.mul (.mul (.mul (.lit 4) (.pow (.atom 0) 8)) (.atom 20)) (.atom 25)))
    (.neg (.mul (.mul (.mul (.lit 14) (.pow (.atom 0) 13)) (.pow (.atom 24) 2)) (.atom 25))))))
    (.add (.add (.mul (.mul (.mul (.lit 12) (.pow (.atom 0) 6)) (.pow (.atom 17) 3)) (.atom 26))
    (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 0) 7)) (.atom 17)) (.atom 18)) (.atom 26)))
    (.add (.mul (.mul (.mul (.lit 4) (.pow (.atom 0) 8)) (.atom 19)) (.atom 26))
    (.add (.mul (.mul (.mul (.lit 18) (.pow (.atom 0) 7)) (.pow (.atom 17) 2)) (.atom 27))
    (.mul (.mul (.mul (.lit 6) (.pow (.atom 0) 8)) (.atom 18)) (.atom 27)))))))

noncomputable def rhsH6 : Term55 :=
  .sub (.sub (.mul (.pow (.atom 0) 7) (.der (.der (hStar56 L376 L1227)))) (pairH58 6)) formH6

end QSR.Integration.Ord.AxisField.Fast
