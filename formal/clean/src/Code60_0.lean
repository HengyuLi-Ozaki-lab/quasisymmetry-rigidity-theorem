import Hidden59
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16000000
set_option maxRecDepth 9000

noncomputable def block0_0 : Term55 :=
  (.add (.add (.add (.add (.mul (.mul (.mul (.add (.mul (.lit 62) (.lit 1024)) (.lit 512)) (.atom 0)) (.atom 2)) (.pow (.atom 17) 9))
    (.mul (.mul (.mul (.mul (.add (.mul (.lit 21) (.lit 1024)) (.lit 256)) (.pow (.atom 0) 5)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 9)))
    (.add (.mul (.mul (.mul (.add (.mul (.lit 18) (.lit 1024)) (.lit 768)) (.pow (.atom 0) 5)) (.atom 3)) (.pow (.atom 17) 9))
    (.mul (.mul (.mul (.add (.mul (.lit 11) (.lit 1024)) (.lit 256)) (.pow (.atom 0) 3)) (.atom 4)) (.pow (.atom 17) 9))))
    (.add (.add (.neg (.mul (.mul (.mul (.mul (.add (.mul (.lit 167) (.lit 1024)) (.lit 0)) (.pow (.atom 0) 2)) (.atom 2)) (.pow (.atom 17) 7)) (.atom 18)))
    (.neg (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 97) (.lit 1024)) (.lit 416)) (.pow (.atom 0) 6)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 7)) (.atom 18))))
    (.add (.neg (.mul (.mul (.mul (.mul (.add (.mul (.lit 86) (.lit 1024)) (.lit 64)) (.pow (.atom 0) 6)) (.atom 3)) (.pow (.atom 17) 7)) (.atom 18)))
    (.add (.neg (.mul (.mul (.mul (.mul (.add (.mul (.lit 41) (.lit 1024)) (.lit 736)) (.pow (.atom 0) 4)) (.atom 4)) (.pow (.atom 17) 7)) (.atom 18)))
    (.mul (.mul (.mul (.mul (.add (.mul (.lit 112) (.lit 1024)) (.lit 256)) (.pow (.atom 0) 3)) (.atom 2)) (.pow (.atom 17) 5)) (.pow (.atom 18) 2))))))
    (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 122) (.lit 1024)) (.lit 192)) (.pow (.atom 0) 7)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 5)) (.pow (.atom 18) 2))
    (.mul (.mul (.mul (.mul (.add (.mul (.lit 108) (.lit 1024)) (.lit 384)) (.pow (.atom 0) 7)) (.atom 3)) (.pow (.atom 17) 5)) (.pow (.atom 18) 2)))
    (.add (.mul (.mul (.mul (.mul (.add (.mul (.lit 44) (.lit 1024)) (.lit 448)) (.pow (.atom 0) 5)) (.atom 4)) (.pow (.atom 17) 5)) (.pow (.atom 18) 2))
    (.neg (.mul (.mul (.mul (.mul (.add (.mul (.lit 9) (.lit 1024)) (.lit 992)) (.pow (.atom 0) 4)) (.atom 2)) (.pow (.atom 17) 3)) (.pow (.atom 18) 3)))))
    (.add (.add (.neg (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 40) (.lit 1024)) (.lit 192)) (.pow (.atom 0) 8)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 3)) (.pow (.atom 18) 3)))
    (.neg (.mul (.mul (.mul (.mul (.add (.mul (.lit 36) (.lit 1024)) (.lit 192)) (.pow (.atom 0) 8)) (.atom 3)) (.pow (.atom 17) 3)) (.pow (.atom 18) 3))))
    (.add (.neg (.mul (.mul (.mul (.mul (.add (.mul (.lit 12) (.lit 1024)) (.lit 0)) (.pow (.atom 0) 6)) (.atom 4)) (.pow (.atom 17) 3)) (.pow (.atom 18) 3)))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 1152) (.pow (.atom 0) 9)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 17)) (.pow (.atom 18) 4))
    (.mul (.mul (.mul (.mul (.lit 1152) (.pow (.atom 0) 9)) (.atom 3)) (.atom 17)) (.pow (.atom 18) 4)))))))

noncomputable def block0_1 : Term55 :=
  (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.add (.mul (.lit 28) (.lit 1024)) (.lit 832)) (.pow (.atom 0) 3)) (.atom 2)) (.pow (.atom 17) 6)) (.atom 19))
    (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 15) (.lit 1024)) (.lit 544)) (.pow (.atom 0) 7)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 6)) (.atom 19)))
    (.add (.mul (.mul (.mul (.mul (.add (.mul (.lit 13) (.lit 1024)) (.lit 704)) (.pow (.atom 0) 7)) (.atom 3)) (.pow (.atom 17) 6)) (.atom 19))
    (.mul (.mul (.mul (.mul (.add (.mul (.lit 7) (.lit 1024)) (.lit 224)) (.pow (.atom 0) 5)) (.atom 4)) (.pow (.atom 17) 6)) (.atom 19))))
    (.add (.add (.neg (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 29) (.lit 1024)) (.lit 960)) (.pow (.atom 0) 4)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 18)) (.atom 19)))
    (.neg (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 30) (.lit 1024)) (.lit 256)) (.pow (.atom 0) 8)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 18)) (.atom 19))))
    (.add (.neg (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 26) (.lit 1024)) (.lit 640)) (.pow (.atom 0) 8)) (.atom 3)) (.pow (.atom 17) 4)) (.atom 18)) (.atom 19)))
    (.add (.neg (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 11) (.lit 1024)) (.lit 448)) (.pow (.atom 0) 6)) (.atom 4)) (.pow (.atom 17) 4)) (.atom 18)) (.atom 19)))
    (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 6) (.lit 1024)) (.lit 480)) (.pow (.atom 0) 9)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.atom 19))))))
    (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 5) (.lit 1024)) (.lit 832)) (.pow (.atom 0) 9)) (.atom 3)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.atom 19))
    (.mul (.mul (.mul (.mul (.mul (.lit 2016) (.pow (.atom 0) 7)) (.atom 4)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.atom 19)))
    (.add (.mul (.mul (.mul (.mul (.lit 1440) (.pow (.atom 0) 5)) (.atom 2)) (.pow (.atom 17) 3)) (.pow (.atom 19) 2))
    (.mul (.mul (.mul (.mul (.mul (.lit 864) (.pow (.atom 0) 9)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 3)) (.pow (.atom 19) 2))))
    (.add (.add (.mul (.mul (.mul (.mul (.lit 768) (.pow (.atom 0) 9)) (.atom 3)) (.pow (.atom 17) 3)) (.pow (.atom 19) 2))
    (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 0) 7)) (.atom 4)) (.pow (.atom 17) 3)) (.pow (.atom 19) 2)))
    (.add (.neg (.mul (.mul (.mul (.mul (.add (.mul (.lit 4) (.lit 1024)) (.lit 64)) (.pow (.atom 0) 4)) (.atom 2)) (.pow (.atom 17) 5)) (.atom 20)))
    (.add (.neg (.mul (.mul (.mul (.mul (.mul (.lit 2432) (.pow (.atom 0) 8)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 5)) (.atom 20)))
    (.neg (.mul (.mul (.mul (.mul (.lit 2112) (.pow (.atom 0) 8)) (.atom 3)) (.pow (.atom 17) 5)) (.atom 20))))))))

noncomputable def block0_2 : Term55 :=
  (.add (.add (.add (.add (.neg (.mul (.mul (.mul (.mul (.lit 1152) (.pow (.atom 0) 6)) (.atom 4)) (.pow (.atom 17) 5)) (.atom 20)))
    (.mul (.mul (.mul (.mul (.mul (.lit 2720) (.pow (.atom 0) 5)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 20)))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 2656) (.pow (.atom 0) 9)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 20))
    (.mul (.mul (.mul (.mul (.mul (.lit 2304) (.pow (.atom 0) 9)) (.atom 3)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 20))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.lit 1056) (.pow (.atom 0) 7)) (.atom 4)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 20))
    (.mul (.mul (.mul (.mul (.lit 352) (.pow (.atom 0) 5)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 21)))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 224) (.pow (.atom 0) 9)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 21))
    (.add (.mul (.mul (.mul (.mul (.lit 192) (.pow (.atom 0) 9)) (.atom 3)) (.pow (.atom 17) 4)) (.atom 21))
    (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 0) 7)) (.atom 4)) (.pow (.atom 17) 4)) (.atom 21))))))
    (.add (.add (.add (.neg (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 16) (.lit 1024)) (.lit 192)) (.pow (.atom 0) 7)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 7)) (.atom 24)))
    (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 58) (.lit 1024)) (.lit 480)) (.pow (.atom 0) 8)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 5)) (.atom 18)) (.atom 24)))
    (.add (.neg (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 52) (.lit 1024)) (.lit 592)) (.pow (.atom 0) 9)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 3)) (.pow (.atom 18) 2)) (.atom 24)))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit 3744) (.pow (.atom 0) 10)) (.atom 1)) (.atom 2)) (.atom 17)) (.pow (.atom 18) 3)) (.atom 24))))
    (.add (.add (.neg (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 11) (.lit 1024)) (.lit 640)) (.pow (.atom 0) 9)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 19)) (.atom 24)))
    (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 8) (.lit 1024)) (.lit 448)) (.pow (.atom 0) 10)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 19)) (.atom 24)))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 1616) (.pow (.atom 0) 10)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 20)) (.atom 24))
    (.add (.mul (.mul (.mul (.mul (.lit 3616) (.pow (.atom 0) 9)) (.atom 2)) (.pow (.atom 17) 5)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.lit 2992) (.pow (.atom 0) 13)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 5)) (.pow (.atom 24) 2)))))))

noncomputable def block0_3 : Term55 :=
  (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit 2496) (.pow (.atom 0) 13)) (.atom 3)) (.pow (.atom 17) 5)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.lit 1008) (.pow (.atom 0) 11)) (.atom 4)) (.pow (.atom 17) 5)) (.pow (.atom 24) 2)))
    (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 12) (.lit 1024)) (.lit 528)) (.pow (.atom 0) 10)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 18)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 5) (.lit 1024)) (.lit 64)) (.pow (.atom 0) 14)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 18)) (.pow (.atom 24) 2))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 4) (.lit 1024)) (.lit 368)) (.pow (.atom 0) 14)) (.atom 3)) (.pow (.atom 17) 3)) (.atom 18)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.lit 2160) (.pow (.atom 0) 12)) (.atom 4)) (.pow (.atom 17) 3)) (.atom 18)) (.pow (.atom 24) 2)))
    (.add (.neg (.mul (.mul (.mul (.mul (.mul (.lit 384) (.pow (.atom 0) 11)) (.atom 2)) (.atom 17)) (.pow (.atom 18) 2)) (.pow (.atom 24) 2)))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 0) 15)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 17)) (.pow (.atom 18) 2)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 0) 15)) (.atom 3)) (.atom 17)) (.pow (.atom 18) 2)) (.pow (.atom 24) 2))))))
    (.add (.add (.add (.neg (.mul (.mul (.mul (.mul (.mul (.lit 768) (.pow (.atom 0) 11)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 19)) (.pow (.atom 24) 2)))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 0) 15)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 19)) (.pow (.atom 24) 2)))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 0) 15)) (.atom 3)) (.pow (.atom 17) 2)) (.atom 19)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 4) (.lit 1024)) (.lit 352)) (.pow (.atom 0) 15)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 3)) (.pow (.atom 24) 3))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 936) (.pow (.atom 0) 16)) (.atom 1)) (.atom 2)) (.atom 17)) (.atom 18)) (.pow (.atom 24) 3))
    (.neg (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 0) 17)) (.atom 2)) (.atom 17)) (.pow (.atom 24) 4))))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 3168) (.pow (.atom 0) 8)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 6)) (.atom 25))
    (.add (.neg (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 7) (.lit 1024)) (.lit 944)) (.pow (.atom 0) 9)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 18)) (.atom 25)))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 0) 10)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.atom 25)))))))

noncomputable def block0_4 : Term55 :=
  (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 624) (.pow (.atom 0) 10)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 19)) (.atom 25))
    (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 6) (.lit 1024)) (.lit 96)) (.pow (.atom 0) 10)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 24)) (.atom 25)))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 2376) (.pow (.atom 0) 14)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 24)) (.atom 25))
    (.mul (.mul (.mul (.mul (.mul (.lit 2016) (.pow (.atom 0) 14)) (.atom 3)) (.pow (.atom 17) 4)) (.atom 24)) (.atom 25))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.lit 936) (.pow (.atom 0) 12)) (.atom 4)) (.pow (.atom 17) 4)) (.atom 24)) (.atom 25))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit 1152) (.pow (.atom 0) 11)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 24)) (.atom 25)))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.lit 1320) (.pow (.atom 0) 15)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 24)) (.atom 25))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 1152) (.pow (.atom 0) 15)) (.atom 3)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 24)) (.atom 25))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit 504) (.pow (.atom 0) 13)) (.atom 4)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 24)) (.atom 25))))))
    (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 1296) (.pow (.atom 0) 16)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 24) 2)) (.atom 25))
    (.mul (.mul (.mul (.mul (.lit 240) (.pow (.atom 0) 11)) (.atom 2)) (.pow (.atom 17) 3)) (.pow (.atom 25) 2)))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 168) (.pow (.atom 0) 15)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 3)) (.pow (.atom 25) 2))
    (.mul (.mul (.mul (.mul (.lit 144) (.pow (.atom 0) 15)) (.atom 3)) (.pow (.atom 17) 3)) (.pow (.atom 25) 2))))
    (.add (.add (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 0) 13)) (.atom 4)) (.pow (.atom 17) 3)) (.pow (.atom 25) 2))
    (.neg (.mul (.mul (.mul (.mul (.mul (.lit 336) (.pow (.atom 0) 9)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 5)) (.atom 26))))
    (.add (.neg (.mul (.mul (.mul (.mul (.mul (.mul (.lit 432) (.pow (.atom 0) 10)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 26)))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 808) (.pow (.atom 0) 11)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 24)) (.atom 26))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit 224) (.pow (.atom 0) 15)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 24)) (.atom 26)))))))

noncomputable def block0_5 : Term55 :=
  (.add (.mul (.mul (.mul (.mul (.mul (.lit 192) (.pow (.atom 0) 15)) (.atom 3)) (.pow (.atom 17) 3)) (.atom 24)) (.atom 26))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 0) 13)) (.atom 4)) (.pow (.atom 17) 3)) (.atom 24)) (.atom 26))
    (.neg (.mul (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 0) 10)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 27)))))

noncomputable def head60_0 : Term55 :=
  (.add (.add block0_0
    (.add block0_1
    block0_2))
    (.add block0_3
    (.add block0_4
    block0_5)))

noncomputable def actual60_0 : Term55 :=
  .mul (.mul (.mul (.lit 3) (.pow (.atom 2) 2)) (.pow (.atom 0) 10))
    Block59.Bpart

end QSR.Integration.Ord.AxisField.Fast
