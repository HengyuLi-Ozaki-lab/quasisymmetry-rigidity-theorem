import BaseAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

noncomputable def scaledRawG : Form65 :=
    (.add (.add (.add (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 496) (.mul (powHW1j (.atom 2) 5) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j x0AG 4) (powHW1j localStep 2)))))
    (.mul (.mul (.lit 208) (.mul (powHW1j (.atom 2) 5) (.atom 3))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul x1AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 896) (.mul (powHW1j (.atom 2) 5) (.atom 3))) (.mul (.mul (.atom 14) x0AG) (.mul x2AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 752) (.mul (powHW1j (.atom 2) 5) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j x1AG 2) (powHW1j localStep 2)))))
    (.mul (.mul (.mul (.lit 144) (powHW1j (.atom 2) 4)) (.mul (.atom 3) (.atom 4))) (.mul (.mul (.atom 1) (powHW1j (.atom 14) 2)) (.mul x0AG (.mul x1AG (powHW1j localStep 2))))))))
    (.add (.add (negHW1j (.mul (.mul (.mul (.lit 432) (powHW1j (.atom 2) 4)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) x0AG) (.mul x1AG (powHW1j localStep 2)))))
    (.add (.mul (.mul (.lit 384) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 4) 2))) (.mul (.atom 14) (.mul (powHW1j x0AG 4) (powHW1j localStep 2))))
    (negHW1j (.mul (.mul (.lit 768) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul x1AG (powHW1j localStep 2)))))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 14) x0AG) (.mul x2AG (powHW1j localStep 2))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 4) 2))) (.mul (.atom 14) (.mul (powHW1j x1AG 2) (powHW1j localStep 2))))
    (negHW1j (.mul (.mul (.lit 240) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 1) 2))) (.mul (.atom 14) (.mul (powHW1j x0AG 4) (powHW1j localStep 2)))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 320) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul x1AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 928) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) x0AG) (.mul x2AG (powHW1j localStep 2)))))
    (negHW1j (.mul (.mul (.lit 784) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 1) 2))) (.mul (.atom 14) (.mul (powHW1j x1AG 2) (powHW1j localStep 2)))))))
    (.add (negHW1j (.mul (.mul (.lit 240) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 6)) (.mul (powHW1j x0AG 3) (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 816) (powHW1j (.atom 2) 4)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) x0AG) (.mul x1AG (powHW1j localStep 2)))))
    (.mul (.mul (.lit 1200) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (powHW1j (.atom 14) 2) (.mul (powHW1j x0AG 3) (powHW1j localStep 2)))))))
    (.add (.add (.mul (.mul (.lit 1600) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) x0AG) (.mul x1AG (powHW1j localStep 2))))
    (.add (.mul (.mul (.lit 272) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (powHW1j (.atom 14) 2) (.mul x2AG (powHW1j localStep 2))))
    (negHW1j (.mul (.mul (.lit 1248) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.atom 14) (.mul (powHW1j x0AG 5) localStep))))))
    (.add (.mul (.mul (.lit 800) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j x0AG 3)) (.mul x1AG localStep)))
    (.add (negHW1j (.mul (.mul (.lit 1792) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul x2AG localStep))))
    (negHW1j (.mul (.mul (.lit 1088) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.mul (.atom 14) x0AG) (.mul (powHW1j x1AG 2) localStep)))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 608) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.mul (.atom 14) x0AG) (.mul x3AG localStep)))
    (.mul (.mul (.lit 1536) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.mul (.atom 14) x1AG) (.mul x2AG localStep))))
    (.add (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 3))) (.mul (.atom 6) (.mul x1AG (powHW1j localStep 2)))))
    (.add (.mul (.mul (.lit 144) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 3) (.mul (powHW1j x0AG 2) (powHW1j localStep 2))))
    (.mul (.mul (.lit 288) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 3) (.mul x1AG (powHW1j localStep 2)))))))
    (.add (.add (.mul (.mul (.lit 960) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) (powHW1j x0AG 2)) (.mul x1AG localStep)))
    (.add (negHW1j (.mul (.mul (.lit 480) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) x0AG) (.mul x2AG localStep))))
    (negHW1j (.mul (.mul (.lit 480) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 2))) (.mul (.atom 6) (.mul (powHW1j x1AG 2) localStep))))))
    (.add (.mul (.mul (.lit 192) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 2) (.mul (powHW1j x0AG 4) localStep)))
    (.add (negHW1j (.mul (.mul (.lit 560) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 2))) (.mul (powHW1j x0AG 2) (.mul x1AG localStep))))
    (.mul (.mul (.lit 1232) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 2))) (.mul x0AG (.mul x2AG localStep)))))))
    (.add (.add (.add (.mul (.mul (.lit 912) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 2) (.mul (powHW1j x1AG 2) localStep)))
    (.add (negHW1j (.mul (.mul (.lit 1536) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (powHW1j x0AG 6))))
    (.mul (.mul (.lit 5376) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul (powHW1j x0AG 4) x1AG)))))
    (.add (negHW1j (.mul (.mul (.lit 2368) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul (powHW1j x0AG 3) x2AG))))
    (.add (negHW1j (.mul (.mul (.lit 1088) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul (powHW1j x0AG 2) (powHW1j x1AG 2)))))
    (.mul (.mul (.lit 896) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul (powHW1j x0AG 2) x3AG))))))
    (.add (.add (.mul (.mul (.lit 384) (.mul (powHW1j (.atom 2) 4) (.atom 14))) (.mul x0AG (.mul x1AG x2AG)))
    (.add (negHW1j (.mul (.mul (.lit 960) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (powHW1j x1AG 3))))
    (.mul (.mul (.lit 192) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul x1AG x3AG)))))
    (.add (.mul (.mul (.lit 192) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (powHW1j x2AG 2)))
    (.add (.mul (.mul (.lit 22032) (powHW1j (.atom 2) 4)) (.mul (powHW1j x0AG 4) (.mul v0AG (powHW1j localStep 2))))
    (negHW1j (.mul (.mul (.lit 6560) (powHW1j (.atom 2) 4)) (.mul (powHW1j x0AG 3) (.mul v1AG (powHW1j localStep 2)))))))))))
    (.add (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 26192) (.mul (powHW1j (.atom 2) 4) (powHW1j x0AG 2))) (.mul x1AG (.mul v0AG (powHW1j localStep 2)))))
    (.mul (.mul (.lit 240) (powHW1j (.atom 2) 4)) (.mul (powHW1j x0AG 2) (.mul v2AG (powHW1j localStep 2)))))
    (.add (.mul (.mul (.lit 304) (.mul (powHW1j (.atom 2) 4) x0AG)) (.mul x1AG (.mul v1AG (powHW1j localStep 2))))
    (.add (.mul (.mul (.lit 3296) (.mul (powHW1j (.atom 2) 4) x0AG)) (.mul x2AG (.mul v0AG (powHW1j localStep 2))))
    (.mul (.mul (.lit 16) (powHW1j (.atom 2) 4)) (.mul x0AG (.mul v3AG (powHW1j localStep 2)))))))
    (.add (.add (.mul (.mul (.lit 3072) (powHW1j (.atom 2) 4)) (.mul (powHW1j x1AG 2) (.mul v0AG (powHW1j localStep 2))))
    (.add (.mul (.mul (.lit 672) (powHW1j (.atom 2) 4)) (.mul x1AG (.mul v2AG (powHW1j localStep 2))))
    (.mul (.mul (.lit 240) (powHW1j (.atom 2) 4)) (.mul x2AG (.mul v1AG (powHW1j localStep 2))))))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 4)) (.mul x3AG (.mul v0AG (powHW1j localStep 2))))
    (.add (.mul (.mul (.mul (.lit 144) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul (powHW1j x0AG 3) (powHW1j localStep 2))))
    (.mul (.mul (.mul (.lit 432) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul x0AG (.mul x1AG (powHW1j localStep 2)))))))))
    (.add (.add (.add (.mul (.mul (.lit 72) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (powHW1j (.atom 14) 3) (.atom 8)) (.mul x1AG (powHW1j localStep 2))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 576) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 8) (powHW1j x0AG 2)) (.mul x1AG localStep))))
    (.mul (.mul (.mul (.lit 288) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 8) x0AG) (.mul x2AG localStep)))))
    (.add (.mul (.mul (.lit 288) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul (powHW1j x1AG 2) localStep)))
    (.add (negHW1j (.mul (.mul (.lit 52) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul (powHW1j v0AG 2) (powHW1j localStep 2)))))
    (.mul (.mul (.mul (.lit 352) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (.atom 14))) (.mul (.mul x0AG v0AG) (.mul v1AG (powHW1j localStep 2)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 300) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) x1AG) (.mul (powHW1j v0AG 2) (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 224) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) v0AG) (.mul v2AG (powHW1j localStep 2)))))
    (negHW1j (.mul (.mul (.lit 188) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j v1AG 2) (powHW1j localStep 2)))))))
    (.add (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 3) (powHW1j (.atom 14) 2)) (.mul (powHW1j x0AG 3) (powHW1j localStep 2))))
    (.add (.mul (.mul (.mul (.lit 96) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (powHW1j (.atom 1) 3))) (.mul (.mul (powHW1j (.atom 14) 2) x0AG) (.mul x1AG (powHW1j localStep 2))))
    (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 3)) (.mul x1AG (powHW1j localStep 2)))))))))
    (.add (.add (.add (.add (negHW1j (.mul (.mul (.mul (.lit 384) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) (powHW1j x0AG 2)) (.mul x1AG localStep))))
    (.mul (.mul (.mul (.lit 192) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) x0AG) (.mul x2AG localStep))))
    (.add (.mul (.mul (.lit 192) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2)) (.mul (powHW1j x1AG 2) localStep)))
    (.add (negHW1j (.mul (.mul (.mul (.lit 1104) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j x0AG 3)) (.mul v0AG (powHW1j localStep 2)))))
    (negHW1j (.mul (.mul (.mul (.lit 72) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul v1AG (powHW1j localStep 2))))))))
    (.add (.add (.mul (.mul (.mul (.lit 864) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) x0AG) (.mul x1AG (.mul v0AG (powHW1j localStep 2)))))
    (.add (.mul (.mul (.mul (.lit 72) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) x0AG) (.mul v2AG (powHW1j localStep 2))))
    (negHW1j (.mul (.mul (.mul (.lit 72) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) x2AG) (.mul v0AG (powHW1j localStep 2)))))))
    (.add (.mul (.mul (.lit 168) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (powHW1j (.atom 14) 2) x0AG) (.mul v1AG (powHW1j localStep 2))))
    (.add (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (powHW1j (.atom 14) 2) x1AG) (.mul v0AG (powHW1j localStep 2)))))
    (negHW1j (.mul (.mul (.lit 84) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (powHW1j (.atom 14) 2) (.mul v2AG (powHW1j localStep 2)))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 768) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) (powHW1j x0AG 4)) (.mul v0AG localStep))))
    (.add (.mul (.mul (.lit 192) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) (powHW1j x0AG 3)) (.mul v1AG localStep)))
    (.mul (.mul (.mul (.lit 2688) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 14))) (.mul (.mul (powHW1j x0AG 2) x1AG) (.mul v0AG localStep)))))
    (.add (.mul (.mul (.lit 192) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul v2AG localStep)))
    (.add (negHW1j (.mul (.mul (.mul (.lit 288) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 14))) (.mul (.mul x0AG x1AG) (.mul v1AG localStep))))
    (negHW1j (.mul (.mul (.mul (.lit 960) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 14))) (.mul (.mul x0AG x2AG) (.mul v0AG localStep)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) x0AG) (.mul v3AG localStep))))
    (.add (negHW1j (.mul (.mul (.lit 768) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) (powHW1j x1AG 2)) (.mul v0AG localStep))))
    (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) x1AG) (.mul v2AG localStep))))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) x2AG) (.mul v1AG localStep)))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) x3AG) (.mul v0AG localStep)))
    (.mul (.mul (.lit 264) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 7)) (.mul (powHW1j x0AG 3) (powHW1j localStep 2)))))))))))
    (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit 264) (powHW1j (.atom 2) 3)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) x0AG) (.mul x1AG (powHW1j localStep 2))))
    (.mul (.mul (.lit 132) (.mul (powHW1j (.atom 2) 3) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 3) (.atom 7)) (.mul x1AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 1056) (powHW1j (.atom 2) 3)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) (powHW1j x0AG 2)) (.mul x1AG localStep))))
    (.add (.mul (.mul (.mul (.lit 528) (powHW1j (.atom 2) 3)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) x0AG) (.mul x2AG localStep)))
    (.mul (.mul (.lit 528) (.mul (powHW1j (.atom 2) 3) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 7)) (.mul (powHW1j x1AG 2) localStep))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 5) x0AG) (.mul v1AG (powHW1j localStep 2)))))
    (.add (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 14) 2))) (.mul (.atom 5) (.mul v2AG (powHW1j localStep 2))))
    (.mul (.mul (.mul (.lit 288) (powHW1j (.atom 2) 3)) (.mul (.atom 14) (.atom 7))) (.mul (.mul x0AG x1AG) (.mul v0AG (powHW1j localStep 2))))))
    (.add (.mul (.mul (.mul (.lit 36) (powHW1j (.atom 2) 2)) (.mul (.atom 3) (.atom 4))) (.mul (.mul (.atom 1) (powHW1j (.atom 14) 2)) (.mul v0AG (.mul v1AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 108) (powHW1j (.atom 2) 2)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) v0AG) (.mul v1AG (powHW1j localStep 2)))))
    (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul (powHW1j v0AG 2) (powHW1j localStep 2))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.mul (.lit 168) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 4) 2) (.atom 14))) (.mul (.mul x0AG v0AG) (.mul v1AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 14) x1AG) (.mul (powHW1j v0AG 2) (powHW1j localStep 2)))))
    (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 14) v0AG) (.mul v2AG (powHW1j localStep 2))))))
    (.add (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 4) 2))) (.mul (.atom 14) (.mul (powHW1j v1AG 2) (powHW1j localStep 2))))
    (.add (.mul (.mul (.lit 168) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul (powHW1j v0AG 2) (powHW1j localStep 2))))
    (.mul (.mul (.mul (.lit 288) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 1) 2) (.atom 14))) (.mul (.mul x0AG v0AG) (.mul v1AG (powHW1j localStep 2)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 368) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) x1AG) (.mul (powHW1j v0AG 2) (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 232) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) v0AG) (.mul v2AG (powHW1j localStep 2)))))
    (negHW1j (.mul (.mul (.lit 196) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.atom 14) (.mul (powHW1j v1AG 2) (powHW1j localStep 2)))))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 60) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) x0AG) (.mul (powHW1j v0AG 2) (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 204) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) v0AG) (.mul v1AG (powHW1j localStep 2)))))
    (negHW1j (.mul (.mul (.lit 216) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) x0AG) (.mul (powHW1j v0AG 2) (powHW1j localStep 2))))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 180) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) v0AG) (.mul v1AG (powHW1j localStep 2))))
    (negHW1j (.mul (.mul (.lit 72) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j x0AG 3)) (.mul (powHW1j v0AG 2) localStep)))))
    (.add (.mul (.mul (.mul (.lit 496) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.atom 14))) (.mul (.mul (powHW1j x0AG 2) v0AG) (.mul v1AG localStep)))
    (.add (negHW1j (.mul (.mul (.mul (.lit 1232) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.atom 14))) (.mul (.mul x0AG x1AG) (.mul (powHW1j v0AG 2) localStep))))
    (negHW1j (.mul (.mul (.mul (.lit 784) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.atom 14))) (.mul (.mul x0AG v0AG) (.mul v2AG localStep)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 520) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x0AG) (.mul (powHW1j v1AG 2) localStep))))
    (.add (.mul (.mul (.mul (.lit 248) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.atom 14))) (.mul (.mul x1AG v0AG) (.mul v1AG localStep)))
    (.mul (.mul (.lit 336) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x2AG) (.mul (powHW1j v0AG 2) localStep)))))
    (.add (.mul (.mul (.lit 152) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) v0AG) (.mul v3AG localStep)))
    (.add (.mul (.mul (.lit 384) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) v1AG) (.mul v2AG localStep)))
    (.mul (.mul (.mul (.lit 240) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.atom 6))) (.mul (.mul x0AG v0AG) (.mul v1AG localStep)))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) v0AG) (.mul v2AG localStep))))
    (.add (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.atom 6) (.mul (powHW1j v1AG 2) localStep))))
    (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (powHW1j x0AG 2) (.mul (powHW1j v0AG 2) localStep)))))
    (.add (negHW1j (.mul (.mul (.lit 456) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.mul x0AG v0AG) (.mul v1AG localStep))))
    (.add (negHW1j (.mul (.mul (.lit 144) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul x1AG (.mul (powHW1j v0AG 2) localStep))))
    (.mul (.mul (.lit 300) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul v0AG (.mul v2AG localStep))))))
    (.add (.add (.mul (.mul (.lit 288) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul (powHW1j v1AG 2) localStep)))
    (.add (.mul (.mul (.lit 480) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (powHW1j x0AG 3) (.mul v0AG v1AG)))
    (.mul (.mul (.lit 192) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (powHW1j x0AG 2) (.mul x1AG (powHW1j v0AG 2))))))
    (.add (negHW1j (.mul (.mul (.lit 976) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (powHW1j x0AG 2) (.mul v0AG v2AG))))
    (.add (negHW1j (.mul (.mul (.lit 688) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x0AG 2) (powHW1j v1AG 2)))))
    (.mul (.mul (.lit 1376) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.mul x0AG x1AG) (.mul v0AG v1AG)))))))))
    (.add (.add (.add (.add (.add (.mul (.mul (.lit 384) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x0AG (.mul x2AG (powHW1j v0AG 2))))
    (.mul (.mul (.lit 416) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x0AG (.mul v0AG v3AG))))
    (.add (.mul (.mul (.lit 720) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x0AG (.mul v1AG v2AG)))
    (.add (negHW1j (.mul (.mul (.lit 192) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x1AG 2) (powHW1j v0AG 2)))))
    (negHW1j (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x1AG (.mul v0AG v2AG)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 240) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x1AG (powHW1j v1AG 2)))))
    (.add (negHW1j (.mul (.mul (.lit 528) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x2AG (.mul v0AG v1AG))))
    (negHW1j (.mul (.mul (.lit 192) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x3AG (powHW1j v0AG 2)))))))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul v1AG v3AG)))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (powHW1j v2AG 2)))
    (.mul (.mul (.lit 2308) (powHW1j (.atom 2) 2)) (.mul (powHW1j x0AG 2) (.mul (powHW1j v0AG 3) (powHW1j localStep 2))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 4028) (.mul (powHW1j (.atom 2) 2) x0AG)) (.mul (powHW1j v0AG 2) (.mul v1AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 384) (powHW1j (.atom 2) 2)) (.mul x1AG (.mul (powHW1j v0AG 3) (powHW1j localStep 2)))))
    (.mul (.mul (.lit 624) (powHW1j (.atom 2) 2)) (.mul (powHW1j v0AG 2) (.mul v2AG (powHW1j localStep 2))))))
    (.add (.mul (.mul (.lit 780) (powHW1j (.atom 2) 2)) (.mul v0AG (.mul (powHW1j v1AG 2) (powHW1j localStep 2))))
    (.add (.mul (.mul (.mul (.lit 36) (.atom 2)) (.mul (.atom 3) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul x0AG (.mul (powHW1j v0AG 2) (powHW1j localStep 2)))))
    (.mul (.mul (.mul (.lit 108) (.atom 2)) (.mul (.atom 3) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul v0AG (.mul v1AG (powHW1j localStep 2))))))))
    (.add (.add (negHW1j (.mul (.mul (.mul (.lit 144) (.atom 2)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 8) x0AG) (.mul v0AG (.mul v1AG localStep)))))
    (.add (.mul (.mul (.mul (.lit 72) (.atom 2)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 8) v0AG) (.mul v2AG localStep)))
    (.mul (.mul (.lit 72) (.mul (.atom 2) (.atom 3))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul (powHW1j v1AG 2) localStep)))))
    (.add (.mul (.mul (.lit 18) (.mul (.atom 2) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j v0AG 4) (powHW1j localStep 2))))
    (.add (.mul (.mul (.mul (.lit 24) (.atom 2)) (.mul (.atom 4) (powHW1j (.atom 1) 3))) (.mul (.mul (powHW1j (.atom 14) 2) x0AG) (.mul (powHW1j v0AG 2) (powHW1j localStep 2))))
    (.mul (.mul (.mul (.lit 24) (.atom 2)) (.mul (.atom 4) (powHW1j (.atom 1) 3))) (.mul (.mul (powHW1j (.atom 14) 2) v0AG) (.mul v1AG (powHW1j localStep 2)))))))))
    (.add (.add (.add (.add (negHW1j (.mul (.mul (.mul (.lit 96) (.atom 2)) (.mul (.atom 4) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) x0AG) (.mul v0AG (.mul v1AG localStep)))))
    (.add (.mul (.mul (.mul (.lit 48) (.atom 2)) (.mul (.atom 4) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) v0AG) (.mul v2AG localStep)))
    (.mul (.mul (.lit 48) (.mul (.atom 2) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2)) (.mul (powHW1j v1AG 2) localStep)))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 276) (.atom 2)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) x0AG) (.mul (powHW1j v0AG 3) (powHW1j localStep 2)))))
    (.add (.mul (.mul (.mul (.lit 198) (.atom 2)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j v0AG 2)) (.mul v1AG (powHW1j localStep 2))))
    (negHW1j (.mul (.mul (.lit 192) (.mul (.atom 2) (.atom 4))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul (powHW1j v0AG 3) localStep)))))))
    (.add (.add (.mul (.mul (.mul (.lit 672) (.atom 2)) (.mul (.atom 4) (.atom 14))) (.mul (.mul x0AG (powHW1j v0AG 2)) (.mul v1AG localStep)))
    (.add (.mul (.mul (.lit 48) (.mul (.atom 2) (.atom 4))) (.mul (.mul (.atom 14) x1AG) (.mul (powHW1j v0AG 3) localStep)))
    (negHW1j (.mul (.mul (.lit 192) (.mul (.atom 2) (.atom 4))) (.mul (.mul (.atom 14) (powHW1j v0AG 2)) (.mul v2AG localStep))))))
    (.add (negHW1j (.mul (.mul (.lit 264) (.mul (.atom 2) (.atom 4))) (.mul (.mul (.atom 14) v0AG) (.mul (powHW1j v1AG 2) localStep))))
    (.add (.mul (.mul (.mul (.lit 66) (.atom 2)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) x0AG) (.mul (powHW1j v0AG 2) (powHW1j localStep 2))))
    (.mul (.mul (.mul (.lit 66) (.atom 2)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) v0AG) (.mul v1AG (powHW1j localStep 2))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.mul (.lit 264) (.atom 2)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) x0AG) (.mul v0AG (.mul v1AG localStep)))))
    (.add (.mul (.mul (.mul (.lit 132) (.atom 2)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) v0AG) (.mul v2AG localStep)))
    (.mul (.mul (.lit 132) (.mul (.atom 2) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 7)) (.mul (powHW1j v1AG 2) localStep)))))
    (.add (.mul (.mul (.lit 72) (.mul (.atom 2) (.atom 14))) (.mul (.mul (.atom 7) (powHW1j v0AG 2)) (.mul v1AG (powHW1j localStep 2))))
    (.add (.mul (.mul (.lit 57) (powHW1j (.atom 1) 2)) (.mul (.atom 14) (.mul (powHW1j v0AG 4) (powHW1j localStep 2))))
    (.mul (.mul (.lit 60) (.mul (.atom 1) (.atom 14))) (.mul x0AG (.mul (powHW1j v0AG 4) localStep))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 234) (.mul (.atom 1) (.atom 14))) (.mul (powHW1j v0AG 3) (.mul v1AG localStep))))
    (.add (.mul (.mul (.lit 96) (.atom 14)) (.mul (powHW1j x0AG 2) (powHW1j v0AG 4)))
    (negHW1j (.mul (.mul (.lit 144) (.atom 14)) (.mul x0AG (.mul (powHW1j v0AG 3) v1AG))))))
    (.add (negHW1j (.mul (.mul (.lit 24) (.atom 14)) (.mul x1AG (powHW1j v0AG 4))))
    (.add (.mul (.mul (.lit 192) (.atom 14)) (.mul (powHW1j v0AG 2) (powHW1j v1AG 2)))
    (negHW1j (.mul (.lit 120) (.mul (powHW1j v0AG 5) (powHW1j localStep 2))))))))))))

noncomputable def leadG {F : Type} [_root_.Field F] (a t p f j s z z1 z2 z3 u : F) : F :=
    (((((-((240*(a^4))*((t^2)*((p^2)*u))))+
    ((1840*(a^4))*((t^2)*(p*u))))+
    (((32*(a^4))*((t^2)*(f*u)))+
    (-((544*((a^2)*t))*((p^2)*(s*z))))))+
    (((-((480*((a^2)*t))*((p^2)*(s*z1))))+
    (-((624*((a^2)*t))*((p*f)*(s*z)))))+
    (((2976*((a^2)*t))*(p*(s*z)))+
    ((-((1536*((a^2)*t))*(p*(s*z1))))+
    ((624*((a^2)*t))*(p*(s*z2)))))))+
    (((((48*((a^2)*t))*(p*(s*z3)))+
    (-((208*((a^2)*t))*(f*(s*z)))))+
    (((192*((a^2)*t))*(f*(s*z1)))+
    (((96*((a^2)*t))*(f*(s*z2)))+
    ((32*((a^2)*t))*(j*(s*z))))))+
    ((((48*((a^2)*t))*(j*(s*z1)))+
    (-((1536*(a^2))*(t*(s*z)))))+
    (((1056*(a^2))*(t*(s*z1)))+
    ((-((976*(a^2))*(t*(s*z2))))+
    ((416*(a^2))*(t*(s*z3))))))))

noncomputable def leadCodeG : Form65 :=
    (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 240) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 2) (.mul (powHW1j (.atom 10) 2) (.atom 13)))))
    (.mul (.mul (.lit 1840) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 10) (.atom 13)))))
    (.add (.mul (.mul (.lit 32) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 11) (.atom 13))))
    (negHW1j (.mul (.mul (.lit 544) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (powHW1j (.atom 10) 2) (.mul signForm2j (.atom 15)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 480) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (powHW1j (.atom 10) 2) (.mul signForm2j (.atom 16)))))
    (negHW1j (.mul (.mul (.lit 624) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.mul (.atom 10) (.atom 11)) (.mul signForm2j (.atom 15))))))
    (.add (.mul (.mul (.lit 2976) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 10) (.mul signForm2j (.atom 15))))
    (.add (negHW1j (.mul (.mul (.lit 1536) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 10) (.mul signForm2j (.atom 16)))))
    (.mul (.mul (.lit 624) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 10) (.mul signForm2j (.atom 17))))))))
    (.add (.add (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 10) (.mul signForm2j (.atom 18))))
    (negHW1j (.mul (.mul (.lit 208) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 11) (.mul signForm2j (.atom 15))))))
    (.add (.mul (.mul (.lit 192) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 11) (.mul signForm2j (.atom 16))))
    (.add (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 11) (.mul signForm2j (.atom 17))))
    (.mul (.mul (.lit 32) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 12) (.mul signForm2j (.atom 15)))))))
    (.add (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 12) (.mul signForm2j (.atom 16))))
    (negHW1j (.mul (.mul (.lit 1536) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul signForm2j (.atom 15))))))
    (.add (.mul (.mul (.lit 1056) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul signForm2j (.atom 16))))
    (.add (negHW1j (.mul (.mul (.lit 976) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul signForm2j (.atom 17)))))
    (.mul (.mul (.lit 416) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul signForm2j (.atom 18)))))))))

noncomputable def corrG {F : Type} [_root_.Field F] (a t p f j s z z1 z2 z3 u : F) : F :=
    (((((-((960*(a^2))*(t*((p^2)*(z^2)))))+
    ((2496*(a^2))*(t*(p*(z^2)))))+
    ((-((1696*((a^2)*t))*(p*(z*z1))))+
    (-((96*((a^2)*t))*(p*(z*z2))))))+
    (((-((240*(a^2))*(t*(p*(z1^2)))))+
    ((384*(a^2))*(t*(f*(z^2)))))+
    ((-((528*((a^2)*t))*(f*(z*z1))))+
    (-((192*(a^2))*(t*(j*(z^2))))))))+
    ((((-((2304*(a^2))*(t*(z^2))))+
    ((2208*(a^2))*(t*(z*z1))))+
    ((-((976*(a^2))*(t*(z*z2))))+
    ((416*(a^2))*(t*(z*z3)))))+
    (((-((1456*(a^2))*(t*(z1^2))))+
    ((720*(a^2))*(t*(z1*z2))))+
    (((48*(a^2))*(t*(z1*z3)))+
    ((48*(a^2))*(t*(z2^2)))))))

noncomputable def corrCodeG : Form65 :=
    (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 960) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j (.atom 10) 2) (powHW1j (.atom 15) 2)))))
    (.mul (.mul (.lit 2496) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 10) (powHW1j (.atom 15) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 1696) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 10) (.mul (.atom 15) (.atom 16)))))
    (negHW1j (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 10) (.mul (.atom 15) (.atom 17)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 240) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 10) (powHW1j (.atom 16) 2)))))
    (.mul (.mul (.lit 384) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 11) (powHW1j (.atom 15) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 528) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 11) (.mul (.atom 15) (.atom 16)))))
    (negHW1j (.mul (.mul (.lit 192) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 12) (powHW1j (.atom 15) 2))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 2304) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (powHW1j (.atom 15) 2))))
    (.mul (.mul (.lit 2208) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 15) (.atom 16)))))
    (.add (negHW1j (.mul (.mul (.lit 976) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 15) (.atom 17)))))
    (.mul (.mul (.lit 416) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 15) (.atom 18))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 1456) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (powHW1j (.atom 16) 2))))
    (.mul (.mul (.lit 720) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 16) (.atom 17)))))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 16) (.atom 18))))
    (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (powHW1j (.atom 17) 2)))))))

noncomputable def diffG : Form65 :=
  subHW1j scaledRawG (.mul (.atom 9) (.add leadCodeG (.mul (.atom 9) corrCodeG)))

set_option maxHeartbeats 4000000000
theorem checkedG : check138 2 0 diffG = true := by decide +kernel

theorem scaledRawG_eval (σ : ℕ → K) :
    scaledRawG.eval σ = scaledG2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (x0AG.eval σ) (x1AG.eval σ) (x2AG.eval σ) (x3AG.eval σ) (v0AG.eval σ) (v1AG.eval σ) (v2AG.eval σ) (v3AG.eval σ) (σ 9*σ 13) := by
  simp only [scaledRawG,scaledG2j,localStep_eval,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]

theorem leadCodeG_eval (σ : ℕ → K) :
    leadCodeG.eval σ = leadG (σ 2) (σ 14) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 13) := by
  simp only [leadCodeG,leadG,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_zero]

theorem corrCodeG_eval (σ : ℕ → K) :
    corrCodeG.eval σ = corrG (σ 2) (σ 14) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 13) := by
  simp only [corrCodeG,corrG,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_zero]


end QSR.Integration.Ord.AxisField.Lower.OriginAG
