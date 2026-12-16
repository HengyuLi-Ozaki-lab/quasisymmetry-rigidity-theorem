import PivotBG
import OrderHBG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
noncomputable def tenHD : Form65 :=
    (.add (.mul (.mul (.lit (-384)) (.mul (.atom 0) (.atom 1))) (.mul (.mul (.atom 2) (.atom 9)) (.mul (.atom 13) (.atom 14))))
    (.lit (48)))

noncomputable def tenHM : Form65 :=
    (.add (.add (.add (.mul (.lit (-48)) (.atom 12))
    (.lit (192)))
    (.mul (.atom 14) (.mul (.atom 9) (.add (.add (.add (.mul (.lit (192)) (.atom 10))
    (.lit (-384)))
    (.mul (.atom 12) (.lit (96))))
    (.mul (.atom 14) (.mul (.atom 9) (.add (.add (.add (.mul (.lit (-192)) (.atom 10))
    (.lit (384)))
    (.mul (.atom 12) (.lit (-96))))
    (.mul (.atom 14) (.mul (.atom 9) (.add (.add (.add (.mul (.lit (192)) (.atom 10))
    (.lit (-384)))
    (.mul (.atom 12) (.lit (96))))
    (.mul (.atom 14) (.mul (.lit (384)) (.atom 9)))))))))))))
    (.mul (.atom 13) (.mul (.atom 2) (.mul (.atom 14) (.add (.add (.mul (.atom 0) (.add (.lit (96))
    (.mul (.atom 14) (.mul (.atom 9) (.add (.lit (-96))
    (.mul (.atom 14) (.add (.mul (.lit (-192)) (.mul (powHW1j (.atom 9) 2) (.atom 14)))
    (.mul (.lit (192)) (.atom 9)))))))))
    (.mul (.atom 13) (.mul (powHW1j (.atom 2) 2) (.mul (powHW1j (.atom 9) 2) (.add (.add (.mul (.lit (-3072)) (.mul (.atom 0) (.atom 10)))
    (.mul (.lit (-28672)) (.atom 0)))
    (.mul (.atom 14) (.add (.mul (.lit (3072)) (.atom 3))
    (.mul (.atom 9) (.add (.mul (.lit (-37888)) (.atom 0))
    (.mul (.lit (-6144)) (.mul (.atom 3) (.atom 14))))))))))))
    (.mul (.atom 1) (.mul (.atom 9) (.add (.add (.mul (.mul (.lit (768)) (.atom 2)) (.mul (.atom 13) (.atom 14)))
    (.mul (.atom 0) (.add (.add (.mul (.lit (-384)) (.atom 10))
    (.lit (-3456)))
    (.mul (.atom 12) (.lit (384))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.mul (.mul (.lit (-18432)) (.atom 1)) (.mul (.atom 2) (.atom 13)))
    (.mul (.atom 0) (.add (.mul (.lit (768)) (.atom 10))
    (.lit (-1536)))))
    (.mul (.atom 14) (.mul (.atom 9) (.add (.add (.mul (.lit (-2304)) (.mul (.atom 0) (.atom 10)))
    (.mul (.lit (4608)) (.atom 0)))
    (.mul (.atom 13) (.add (.mul (.lit (6144)) (.mul (.atom 1) (.atom 2)))
    (.mul (.lit (-1536)) (.mul (.atom 2) (.atom 14)))))))))))))))))))

noncomputable def tenHQ : Form65 :=
    (.add (.add (.lit (8))
    (.mul (.atom 14) (.mul (.atom 9) (.add (.lit (-4))
    (.mul (.atom 14) (.mul (.atom 9) (.add (.lit (4))
    (.mul (.atom 14) (.add (.mul (.lit (4)) (.mul (powHW1j (.atom 9) 2) (.atom 14)))
    (.mul (.lit (-4)) (.atom 9)))))))))))
    (.mul (.atom 13) (.mul (.atom 2) (.mul (.atom 9) (.add (.mul (.mul (.atom 0) (powHW1j (.atom 2) 2)) (.mul (.atom 13) (.add (.lit (-256))
    (.mul (.atom 14) (.add (.mul (.lit (-384)) (.mul (powHW1j (.atom 9) 2) (.atom 14)))
    (.mul (.lit (256)) (.atom 9)))))))
    (.mul (.atom 1) (.mul (.atom 9) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (-32)) (.atom 0))
    (.mul (.atom 14) (.add (.mul (.lit (64)) (.mul (.atom 0) (.atom 9)))
    (.mul (.mul (.lit (256)) (.atom 1)) (.mul (.atom 2) (.mul (.atom 9) (.atom 13)))))))))))))))

noncomputable def sum10H : Form65 :=
    (.add (.mul tenHD gap10D)
    (.add (.mul tenHM gap10M)
    (.mul tenHQ gap10Q)))

noncomputable def z10H : Form65 :=
    (.add (.mul (.mul (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 9) 2)) (.mul (powHW1j (.atom 13) 2) (.mul (.atom 14) (.add (.add (.add (.add (.add (.mul (.lit (24576)) (.atom 10))
    (.lit (-36864)))
    (.mul (.atom 11) (.lit (3072))))
    (.mul (.atom 16) (.lit (3072))))
    (.mul (.atom 12) (.add (.add (.mul (.lit (-3072)) (.atom 10))
    (.lit (12288)))
    (.mul (.atom 12) (.lit (-3072))))))
    (.mul (.atom 13) (.mul (.atom 2) (.add (.add (.mul (.mul (.lit (6144)) (.atom 0)) (.mul (.atom 10) (.atom 14)))
    (.mul (.mul (.lit (6144)) (.atom 0)) (.mul (.atom 12) (.atom 14))))
    (.mul (.atom 9) (.add (.add (.mul (.mul (.lit (2359296)) (.atom 0)) (.mul (powHW1j (.atom 2) 2) (.atom 13)))
    (.mul (.lit (24576)) (.mul (.atom 0) (powHW1j (.atom 14) 2))))
    (.mul (.atom 1) (.mul (.atom 14) (.add (.mul (.mul (.lit (147456)) (.atom 2)) (.mul (.atom 13) (.atom 14)))
    (.mul (.atom 0) (.add (.mul (.lit (-49152)) (.atom 10))
    (.lit (-147456)))))))))))))))) jetGap0)
    (.add (.mul (.mul (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 9) 2)) (.mul (powHW1j (.atom 13) 2) (.mul (.atom 14) (.add (.add (.add (.mul (.lit (-3072)) (.atom 10))
    (.lit (12288)))
    (.mul (.atom 12) (.lit (-3072))))
    (.mul (.atom 13) (.add (.mul (.mul (.lit (-110592)) (.mul (.atom 0) (.atom 1))) (.mul (.atom 2) (.mul (.atom 9) (.atom 14))))
    (.mul (.mul (.lit (-196608)) (.atom 0)) (.mul (powHW1j (.atom 2) 3) (.mul (.atom 9) (.atom 13)))))))))) jetGap1)
    (.mul (.add (.mul (.mul (.lit (-98304)) (.mul (.atom 0) (powHW1j (.atom 2) 5))) (.mul (powHW1j (.atom 9) 3) (.mul (powHW1j (.atom 13) 4) (.atom 14))))
    (.mul (.mul (.lit (3072)) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 13) 2) (.atom 14))))) jetGap2)))

noncomputable def combo10H : Form65 :=
    (.add sum10H
    z10H)

noncomputable def big10H : Form65 :=
    (.mul (.lit (12)) rawHBG)

noncomputable def lead10H : Form65 :=
    (.mul (.lit (2)) (.mul (.atom 14) factorH))

open CutBB

noncomputable def tape10H : Tape :=
  .add (.add (.pair tenHD gap10D)
    (.add (.pair tenHM gap10M)
    (.pair tenHQ gap10Q))) (.term z10H)

theorem Shear8.clear10H {σ : ℕ → K} (a : Shear8 σ) : z10H.eval σ=0 := by
  unfold z10H
  apply a.zeta

end QSR.Integration.Ord.AxisField.Lower.OriginAS
