import Row66
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

noncomputable def row66P0 : Row66 :=
  ⟨4,2,(.mul (.pow (.atom 0) 3) (.atom 2)),principalP66,
    (.mul (.lit 2) (.atom 0)),
    (.mul (.lit 2) (.atom 0)),
    (.mul (.mul (.mul (.lit 8) (.atom 0)) (.atom 17)) (.atom 19)),
    (.mul (.mul (.mul (.lit (-1)) (.lit 56)) (.pow (.atom 17) 2)) (.atom 18))⟩

noncomputable def row66P1 : Row66 :=
  ⟨5,3,(.mul (.pow (.atom 0) 3) (.atom 2)),(.der principalP66),
    (.lit 0),
    (.lit 0),
    (.add (.mul (.mul (.mul (.lit 24) (.atom 0)) (.atom 18)) (.atom 19))
    (.add (.mul (.mul (.mul (.lit 8) (.atom 0)) (.atom 17)) (.atom 20))
    (.mul (.mul (.mul (.lit 6) (.pow (.atom 0) 7)) (.atom 24)) (.atom 25)))),
    (.add (.mul (.mul (.mul (.lit (-1)) (.lit 128)) (.atom 17)) (.pow (.atom 18) 2))
    (.mul (.mul (.mul (.lit 20) (.pow (.atom 0) 6)) (.atom 17)) (.pow (.atom 24) 2)))⟩

noncomputable def row66P2 : Row66 :=
  ⟨6,4,(.mul (.pow (.atom 0) 3) (.atom 2)),(.der (.der principalP66)),
    (.lit 0),
    (.lit 0),
    (.add (.mul (.mul (.mul (.lit 32) (.atom 0)) (.atom 18)) (.atom 20))
    (.add (.mul (.mul (.mul (.lit 8) (.atom 0)) (.atom 17)) (.atom 21))
    (.mul (.mul (.mul (.lit 8) (.pow (.atom 0) 7)) (.atom 24)) (.atom 26)))),
    (.add (.mul (.mul (.lit (-1)) (.lit 128)) (.pow (.atom 18) 3))
    (.mul (.mul (.mul (.lit 40) (.pow (.atom 0) 6)) (.atom 18)) (.pow (.atom 24) 2)))⟩

noncomputable def row66P3 : Row66 :=
  ⟨7,5,(.mul (.pow (.atom 0) 2) (.atom 2)),(.der (.der (.der principalP66))),
    (.lit 0),
    (.lit 0),
    (.add (.mul (.mul (.lit 40) (.atom 18)) (.atom 21))
    (.add (.mul (.mul (.lit 8) (.atom 17)) (.atom 22))
    (.mul (.mul (.mul (.lit 10) (.pow (.atom 0) 6)) (.atom 24)) (.atom 27)))),
    (.lit 0)⟩

noncomputable def row66H0 : Row66 :=
  ⟨5,3,(.lit 1),principalH66,
    (.lit 0),
    (.lit 0),
    (.add (.mul (.mul (.mul (.mul (.lit (-1)) (.lit 2)) (.atom 0)) (.atom 19)) (.atom 24))
    (.add (.mul (.mul (.mul (.lit 2) (.atom 0)) (.atom 18)) (.atom 25))
    (.mul (.mul (.mul (.lit 2) (.atom 0)) (.atom 17)) (.atom 26)))),
    (.mul (.mul (.mul (.lit 30) (.atom 17)) (.atom 18)) (.atom 24))⟩

noncomputable def row66H1 : Row66 :=
  ⟨6,4,(.lit 1),(.der principalH66),
    (.lit 0),
    (.lit 0),
    (.add (.mul (.mul (.mul (.mul (.lit (-1)) (.lit 4)) (.atom 0)) (.atom 20)) (.atom 24))
    (.add (.mul (.mul (.mul (.lit 4) (.atom 0)) (.atom 18)) (.atom 26))
    (.mul (.mul (.mul (.lit 2) (.atom 0)) (.atom 17)) (.atom 27)))),
    (.add (.mul (.mul (.lit 28) (.pow (.atom 18) 2)) (.atom 24))
    (.mul (.mul (.mul (.lit (-1)) (.lit 2)) (.pow (.atom 0) 6)) (.pow (.atom 24) 3)))⟩

noncomputable def row66H2 : Row66 :=
  ⟨7,5,(.lit 1),(.der (.der principalH66)),
    (.lit 0),
    (.lit 0),
    (.add (.mul (.mul (.mul (.mul (.lit (-1)) (.lit 6)) (.atom 0)) (.atom 21)) (.atom 24))
    (.add (.mul (.mul (.mul (.lit 6) (.atom 0)) (.atom 18)) (.atom 27))
    (.mul (.mul (.mul (.lit 2) (.atom 0)) (.atom 17)) (.atom 28)))),
    (.lit 0)⟩

noncomputable def row66G0 : Row66 :=
  ⟨6,4,(.mul (.pow (.atom 0) 5) (.pow (.atom 2) 2)),principalG66,
    (.lit 0),
    (.lit 0),
    (.add (.mul (.mul (.mul (.mul (.lit 8) (.atom 0)) (.atom 2)) (.atom 18)) (.atom 20))
    (.mul (.mul (.mul (.mul (.lit 2) (.pow (.atom 0) 7)) (.atom 2)) (.atom 24)) (.atom 26))),
    (.add (.add (.add (.mul (.mul (.mul (.lit (-1)) (.lit 64)) (.atom 2)) (.pow (.atom 18) 3))
    (.mul (.mul (.mul (.mul (.lit 16) (.pow (.atom 0) 4)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 18) 3)))
    (.add (.mul (.mul (.mul (.lit 16) (.pow (.atom 0) 4)) (.atom 3)) (.pow (.atom 18) 3))
    (.mul (.mul (.mul (.mul (.mul (.lit 52) (.pow (.atom 0) 5)) (.atom 1)) (.atom 2)) (.pow (.atom 18) 2)) (.atom 24))))
    (.add (.add (.mul (.mul (.mul (.mul (.lit 2) (.pow (.atom 0) 6)) (.atom 2)) (.atom 18)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.lit 4) (.pow (.atom 0) 10)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 18)) (.pow (.atom 24) 2)))
    (.add (.mul (.mul (.mul (.mul (.lit 4) (.pow (.atom 0) 10)) (.atom 3)) (.atom 18)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.lit 13) (.pow (.atom 0) 11)) (.atom 1)) (.atom 2)) (.pow (.atom 24) 3)))))⟩

noncomputable def row66B0 : Row66 :=
  ⟨9,4,(.mul (.pow (.atom 0) 6) (.mul (.lit 3) (.pow (.atom 2) 2))),Block66.Bpart,
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.lit 408) (.pow (.atom 0) 2)) (.atom 1)) (.pow (.atom 2) 2)) (.pow (.atom 18) 2))
    (.mul (.mul (.mul (.mul (.neg (.lit 288)) (.pow (.atom 0) 6)) (.pow (.atom 1) 3)) (.pow (.atom 2) 2)) (.pow (.atom 18) 2)))
    (.add (.mul (.mul (.mul (.mul (.mul (.neg (.lit 288)) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.atom 3)) (.pow (.atom 18) 2))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 0) 5)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 17)) (.pow (.atom 18) 2))
    (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 0) 5)) (.atom 3)) (.atom 17)) (.pow (.atom 18) 2)))))
    (.add (.add (.mul (.mul (.mul (.mul (.lit 228) (.pow (.atom 0) 3)) (.pow (.atom 2) 2)) (.atom 18)) (.atom 24))
    (.mul (.mul (.mul (.mul (.mul (.neg (.add (.mul (.lit 1) (.lit 1024)) (.lit 212))) (.pow (.atom 0) 7)) (.pow (.atom 1) 2)) (.pow (.atom 2) 2)) (.atom 18)) (.atom 24)))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 0) 11)) (.pow (.atom 1) 4)) (.pow (.atom 2) 2)) (.atom 18)) (.atom 24))
    (.add (.mul (.mul (.mul (.mul (.mul (.neg (.lit 300)) (.pow (.atom 0) 7)) (.atom 2)) (.atom 3)) (.atom 18)) (.atom 24))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit 144) (.pow (.atom 0) 11)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 3)) (.atom 18)) (.atom 24))))))
    (.add (.add (.add (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 0) 11)) (.pow (.atom 3) 2)) (.atom 18)) (.atom 24))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit 936) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.atom 17)) (.atom 18)) (.atom 24)))
    (.add (.mul (.mul (.mul (.mul (.mul (.neg (.lit 228)) (.pow (.atom 0) 7)) (.atom 2)) (.atom 18)) (.atom 23)) (.atom 24))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 0) 11)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 18)) (.atom 23)) (.atom 24))
    (.mul (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 0) 11)) (.atom 3)) (.atom 18)) (.atom 23)) (.atom 24)))))
    (.add (.add (.mul (.mul (.mul (.mul (.neg (.lit 360)) (.pow (.atom 0) 8)) (.atom 1)) (.pow (.atom 2) 2)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.lit 234) (.pow (.atom 0) 12)) (.pow (.atom 1) 3)) (.pow (.atom 2) 2)) (.pow (.atom 24) 2)))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 234) (.pow (.atom 0) 12)) (.atom 1)) (.atom 2)) (.atom 3)) (.pow (.atom 24) 2))
    (.add (.mul (.mul (.mul (.mul (.neg (.lit 96)) (.pow (.atom 0) 7)) (.atom 2)) (.atom 17)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.lit 234) (.pow (.atom 0) 12)) (.atom 1)) (.atom 2)) (.atom 23)) (.pow (.atom 24) 2))))))),
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 0) 5)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 17)) (.pow (.atom 18) 2))
    (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 0) 5)) (.atom 3)) (.atom 17)) (.pow (.atom 18) 2)))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 936) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.atom 17)) (.atom 18)) (.atom 24))
    (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.lit 96)) (.pow (.atom 0) 7)) (.atom 2)) (.atom 17)) (.pow (.atom 24) 2)))),
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 6) (.lit 1024)) (.lit 480)) (.pow (.atom 0) 5)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.atom 19))
    (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 5) (.lit 1024)) (.lit 832)) (.pow (.atom 0) 5)) (.atom 3)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.atom 19))
    (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 1) (.lit 1024)) (.lit 992)) (.pow (.atom 0) 3)) (.atom 4)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.atom 19))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 2) (.lit 1024)) (.lit 672)) (.atom 0)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 20))
    (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 2) (.lit 1024)) (.lit 608)) (.pow (.atom 0) 5)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 20)))
    (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 2) (.lit 1024)) (.lit 256)) (.pow (.atom 0) 5)) (.atom 3)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 20))
    (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 1) (.lit 1024)) (.lit 32)) (.pow (.atom 0) 3)) (.atom 4)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 20)))))
    (.add (.add (.mul (.mul (.mul (.mul (.lit 352) (.atom 0)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 21))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 224) (.pow (.atom 0) 5)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 21))
    (.mul (.mul (.mul (.mul (.lit 192) (.pow (.atom 0) 5)) (.atom 3)) (.pow (.atom 17) 4)) (.atom 21))))
    (.add (.add (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 0) 3)) (.atom 4)) (.pow (.atom 17) 4)) (.atom 21))
    (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 8) (.lit 1024)) (.lit 448)) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 19)) (.atom 24)))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 1) (.lit 1024)) (.lit 592)) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 20)) (.atom 24))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.lit 768)) (.pow (.atom 0) 7)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 19)) (.pow (.atom 24) 2))))))
    (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 0) 11)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 19)) (.pow (.atom 24) 2))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 0) 11)) (.atom 3)) (.pow (.atom 17) 2)) (.atom 19)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.atom 25))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 1) (.lit 1024)) (.lit 128)) (.pow (.atom 0) 7)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 24)) (.atom 25))
    (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 1) (.lit 1024)) (.lit 296)) (.pow (.atom 0) 11)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 24)) (.atom 25)))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 1) (.lit 1024)) (.lit 128)) (.pow (.atom 0) 11)) (.atom 3)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 24)) (.atom 25))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit 504) (.pow (.atom 0) 9)) (.atom 4)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 24)) (.atom 25)))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 1) (.lit 1024)) (.lit 272)) (.pow (.atom 0) 12)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 24) 2)) (.atom 25))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.lit 432)) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 26))
    (.mul (.mul (.mul (.mul (.mul (.lit 808) (.pow (.atom 0) 7)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 24)) (.atom 26))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 224) (.pow (.atom 0) 11)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 24)) (.atom 26))
    (.mul (.mul (.mul (.mul (.mul (.lit 192) (.pow (.atom 0) 11)) (.atom 3)) (.pow (.atom 17) 3)) (.atom 24)) (.atom 26)))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 0) 9)) (.atom 4)) (.pow (.atom 17) 3)) (.atom 24)) (.atom 26))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.lit 48)) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 27))))))),
    (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (-1)) (.add (.mul (.lit 9) (.lit 1024)) (.lit 992))) (.atom 2)) (.pow (.atom 17) 3)) (.pow (.atom 18) 3))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.add (.mul (.lit 40) (.lit 1024)) (.lit 192))) (.pow (.atom 0) 4)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 3)) (.pow (.atom 18) 3)))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.add (.mul (.lit 36) (.lit 1024)) (.lit 192))) (.pow (.atom 0) 4)) (.atom 3)) (.pow (.atom 17) 3)) (.pow (.atom 18) 3))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.add (.mul (.lit 12) (.lit 1024)) (.lit 0))) (.pow (.atom 0) 2)) (.atom 4)) (.pow (.atom 17) 3)) (.pow (.atom 18) 3))
    (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.add (.mul (.lit 52) (.lit 1024)) (.lit 592))) (.pow (.atom 0) 5)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 3)) (.pow (.atom 18) 2)) (.atom 24)))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 12) (.lit 1024)) (.lit 528)) (.pow (.atom 0) 6)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 18)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 5) (.lit 1024)) (.lit 64)) (.pow (.atom 0) 10)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 18)) (.pow (.atom 24) 2)))
    (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 4) (.lit 1024)) (.lit 368)) (.pow (.atom 0) 10)) (.atom 3)) (.pow (.atom 17) 3)) (.atom 18)) (.pow (.atom 24) 2))
    (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 2) (.lit 1024)) (.lit 112)) (.pow (.atom 0) 8)) (.atom 4)) (.pow (.atom 17) 3)) (.atom 18)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 4) (.lit 1024)) (.lit 352)) (.pow (.atom 0) 11)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 3)) (.pow (.atom 24) 3))))))⟩

noncomputable def row66B1 : Row66 :=
  ⟨10,5,(.mul (.pow (.atom 0) 6) (.mul (.lit 3) (.pow (.atom 2) 2))),(.der Block66.Bpart),
    (.add (.add (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 0) 5)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 18) 3))
    (.add (.mul (.mul (.mul (.lit 288) (.pow (.atom 0) 5)) (.atom 3)) (.pow (.atom 18) 3))
    (.mul (.mul (.mul (.mul (.mul (.lit 936) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.pow (.atom 18) 2)) (.atom 24))))
    (.add (.add (.mul (.mul (.mul (.mul (.neg (.lit 324)) (.pow (.atom 0) 7)) (.atom 2)) (.atom 18)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 0) 11)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 18)) (.pow (.atom 24) 2)))
    (.add (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 0) 11)) (.atom 3)) (.atom 18)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.lit 234) (.pow (.atom 0) 12)) (.atom 1)) (.atom 2)) (.pow (.atom 24) 3))))),
    (.add (.add (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 0) 5)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 18) 3))
    (.add (.mul (.mul (.mul (.lit 288) (.pow (.atom 0) 5)) (.atom 3)) (.pow (.atom 18) 3))
    (.mul (.mul (.mul (.mul (.mul (.lit 936) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.pow (.atom 18) 2)) (.atom 24))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.lit 324)) (.pow (.atom 0) 7)) (.atom 2)) (.atom 18)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 0) 11)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 18)) (.pow (.atom 24) 2)))
    (.add (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 0) 11)) (.atom 3)) (.atom 18)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.lit 234) (.pow (.atom 0) 12)) (.atom 1)) (.atom 2)) (.pow (.atom 24) 3))))),
    (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 17) (.lit 1024)) (.lit 448)) (.pow (.atom 0) 5)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 17)) (.pow (.atom 18) 3)) (.atom 19))
    (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 16) (.lit 1024)) (.lit 128)) (.pow (.atom 0) 5)) (.atom 3)) (.atom 17)) (.pow (.atom 18) 3)) (.atom 19))
    (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 3) (.lit 1024)) (.lit 960)) (.pow (.atom 0) 3)) (.atom 4)) (.atom 17)) (.pow (.atom 18) 3)) (.atom 19))))
    (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 7) (.lit 1024)) (.lit 992)) (.atom 0)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.atom 20))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 14) (.lit 1024)) (.lit 256)) (.pow (.atom 0) 5)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.atom 20))
    (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 12) (.lit 1024)) (.lit 576)) (.pow (.atom 0) 5)) (.atom 3)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.atom 20)))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 5) (.lit 1024)) (.lit 64)) (.pow (.atom 0) 3)) (.atom 4)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.atom 20))
    (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 4) (.lit 1024)) (.lit 32)) (.atom 0)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 21))
    (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 3) (.lit 1024)) (.lit 480)) (.pow (.atom 0) 5)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 21))))
    (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 3) (.lit 1024)) (.lit 0)) (.pow (.atom 0) 5)) (.atom 3)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 21))
    (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 1) (.lit 1024)) (.lit 416)) (.pow (.atom 0) 3)) (.atom 4)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 21))
    (.mul (.mul (.mul (.mul (.lit 352) (.atom 0)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 22))))))
    (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.lit 224) (.pow (.atom 0) 5)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 22))
    (.add (.mul (.mul (.mul (.mul (.lit 192) (.pow (.atom 0) 5)) (.atom 3)) (.pow (.atom 17) 4)) (.atom 22))
    (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 0) 3)) (.atom 4)) (.pow (.atom 17) 4)) (.atom 22))))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 43) (.lit 1024)) (.lit 608)) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.atom 17)) (.pow (.atom 18) 2)) (.atom 19)) (.atom 24))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 22) (.lit 1024)) (.lit 256)) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 20)) (.atom 24))
    (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 2) (.lit 1024)) (.lit 512)) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 21)) (.atom 24)))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.add (.mul (.lit 2) (.lit 1024)) (.lit 88))) (.pow (.atom 0) 7)) (.atom 2)) (.atom 17)) (.atom 18)) (.atom 19)) (.pow (.atom 24) 2))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 1) (.lit 1024)) (.lit 944)) (.pow (.atom 0) 11)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 17)) (.atom 18)) (.atom 19)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 1) (.lit 1024)) (.lit 800)) (.pow (.atom 0) 11)) (.atom 3)) (.atom 17)) (.atom 18)) (.atom 19)) (.pow (.atom 24) 2))))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 432) (.pow (.atom 0) 9)) (.atom 4)) (.atom 17)) (.atom 18)) (.atom 19)) (.pow (.atom 24) 2))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.lit 312)) (.pow (.atom 0) 7)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 20)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit 384) (.pow (.atom 0) 11)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 20)) (.pow (.atom 24) 2)))))))
    (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.lit 336) (.pow (.atom 0) 11)) (.atom 3)) (.pow (.atom 17) 2)) (.atom 20)) (.pow (.atom 24) 2))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 144) (.pow (.atom 0) 9)) (.atom 4)) (.pow (.atom 17) 2)) (.atom 20)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 1) (.lit 1024)) (.lit 920)) (.pow (.atom 0) 12)) (.atom 1)) (.atom 2)) (.atom 17)) (.atom 19)) (.pow (.atom 24) 3))))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 4) (.lit 1024)) (.lit 224)) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.atom 17)) (.pow (.atom 18) 3)) (.atom 25))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 2) (.lit 1024)) (.lit 760)) (.pow (.atom 0) 7)) (.atom 2)) (.atom 17)) (.pow (.atom 18) 2)) (.atom 24)) (.atom 25))
    (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 3) (.lit 1024)) (.lit 432)) (.pow (.atom 0) 11)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 17)) (.pow (.atom 18) 2)) (.atom 24)) (.atom 25)))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 3) (.lit 1024)) (.lit 96)) (.pow (.atom 0) 11)) (.atom 3)) (.atom 17)) (.pow (.atom 18) 2)) (.atom 24)) (.atom 25))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 1008) (.pow (.atom 0) 9)) (.atom 4)) (.atom 17)) (.pow (.atom 18) 2)) (.atom 24)) (.atom 25))
    (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 10) (.lit 1024)) (.lit 56)) (.pow (.atom 0) 12)) (.atom 1)) (.atom 2)) (.atom 17)) (.atom 18)) (.pow (.atom 24) 2)) (.atom 25))))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 492) (.pow (.atom 0) 13)) (.atom 2)) (.atom 17)) (.pow (.atom 24) 3)) (.atom 25))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 252) (.pow (.atom 0) 17)) (.pow (.atom 1) 2)) (.atom 2)) (.atom 17)) (.pow (.atom 24) 3)) (.atom 25))
    (.mul (.mul (.mul (.mul (.mul (.lit 216) (.pow (.atom 0) 17)) (.atom 3)) (.atom 17)) (.pow (.atom 24) 3)) (.atom 25))))))
    (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.lit 108) (.pow (.atom 0) 15)) (.atom 4)) (.atom 17)) (.pow (.atom 24) 3)) (.atom 25))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.lit 1008)) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.atom 26))
    (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 5) (.lit 1024)) (.lit 152)) (.pow (.atom 0) 7)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 24)) (.atom 26))))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 2) (.lit 1024)) (.lit 384)) (.pow (.atom 0) 11)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 24)) (.atom 26))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 2) (.lit 1024)) (.lit 64)) (.pow (.atom 0) 11)) (.atom 3)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 24)) (.atom 26))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit 960) (.pow (.atom 0) 9)) (.atom 4)) (.pow (.atom 17) 2)) (.atom 18)) (.atom 24)) (.atom 26)))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 2) (.lit 1024)) (.lit 452)) (.pow (.atom 0) 12)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 24) 2)) (.atom 26))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.lit 624)) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 18)) (.atom 27))
    (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 1) (.lit 1024)) (.lit 40)) (.pow (.atom 0) 7)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 24)) (.atom 27))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit 280) (.pow (.atom 0) 11)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 3)) (.atom 24)) (.atom 27))
    (.mul (.mul (.mul (.mul (.mul (.lit 240) (.pow (.atom 0) 11)) (.atom 3)) (.pow (.atom 17) 3)) (.atom 24)) (.atom 27)))
    (.add (.mul (.mul (.mul (.mul (.mul (.lit 120) (.pow (.atom 0) 9)) (.atom 4)) (.pow (.atom 17) 3)) (.atom 24)) (.atom 27))
    (.mul (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.lit 48)) (.pow (.atom 0) 6)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 4)) (.atom 28)))))))),
    (.add (.add (.add (.mul (.mul (.mul (.mul (.lit (-1)) (.add (.mul (.lit 29) (.lit 1024)) (.lit 928))) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 18) 4))
    (.add (.mul (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.add (.mul (.lit 121) (.lit 1024)) (.lit 704))) (.pow (.atom 0) 4)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 18) 4))
    (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.add (.mul (.lit 109) (.lit 1024)) (.lit 704))) (.pow (.atom 0) 4)) (.atom 3)) (.pow (.atom 17) 2)) (.pow (.atom 18) 4))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.add (.mul (.lit 36) (.lit 1024)) (.lit 0))) (.pow (.atom 0) 2)) (.atom 4)) (.pow (.atom 17) 2)) (.pow (.atom 18) 4))
    (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.lit (-1)) (.add (.mul (.lit 247) (.lit 1024)) (.lit 160))) (.pow (.atom 0) 5)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 18) 3)) (.atom 24)))
    (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 57) (.lit 1024)) (.lit 784)) (.pow (.atom 0) 6)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 15) (.lit 1024)) (.lit 80)) (.pow (.atom 0) 10)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.pow (.atom 24) 2)))))
    (.add (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 13) (.lit 1024)) (.lit 176)) (.pow (.atom 0) 10)) (.atom 3)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.pow (.atom 24) 2))
    (.add (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 5) (.lit 1024)) (.lit 736)) (.pow (.atom 0) 8)) (.atom 4)) (.pow (.atom 17) 2)) (.pow (.atom 18) 2)) (.pow (.atom 24) 2))
    (.mul (.mul (.mul (.mul (.mul (.mul (.add (.mul (.lit 40) (.lit 1024)) (.lit 152)) (.pow (.atom 0) 11)) (.atom 1)) (.atom 2)) (.pow (.atom 17) 2)) (.atom 18)) (.pow (.atom 24) 3))))
    (.add (.add (.mul (.mul (.mul (.mul (.add (.mul (.lit 2) (.lit 1024)) (.lit 376)) (.pow (.atom 0) 12)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 24) 4))
    (.mul (.mul (.mul (.mul (.mul (.lit 768) (.pow (.atom 0) 16)) (.pow (.atom 1) 2)) (.atom 2)) (.pow (.atom 17) 2)) (.pow (.atom 24) 4)))
    (.add (.mul (.mul (.mul (.mul (.lit 648) (.pow (.atom 0) 16)) (.atom 3)) (.pow (.atom 17) 2)) (.pow (.atom 24) 4))
    (.mul (.mul (.mul (.mul (.lit 360) (.pow (.atom 0) 14)) (.atom 4)) (.pow (.atom 17) 2)) (.pow (.atom 24) 4))))))⟩

end QSR.Integration.Ord.AxisField.Fast
