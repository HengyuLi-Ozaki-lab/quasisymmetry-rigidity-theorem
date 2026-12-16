import JetBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}

set_option maxHeartbeats 6200000000
set_option maxRecDepth 265000

noncomputable def lowb : Triple :=
 ⟨(.add (.add (.mul (.atom 12) (.add (.mul (.lit (-288)) (powHW1j (.atom 10) 2))
    (.mul (.lit (1728)) (.atom 12))))
    (.mul (.atom 11) (.add (.mul (.lit (96)) (.atom 12))
    (.add (.mul (.lit (48)) (.atom 11))
    (.mul (.lit (80)) (powHW1j (.atom 10) 2))))))
    (.mul (.atom 14) (.add (.mul (.atom 9) (.add (.mul (.lit (1536)) (powHW1j (.atom 10) 2))
    (.add (.mul (.lit (1728)) (.atom 11))
    (.mul (.lit (4608)) (.atom 12)))))
    (.mul (.atom 2) (.mul (.atom 13) (.add (.mul (.atom 2) (.mul (.atom 13) (.mul (.atom 14) (.add (.mul (.lit (-1536)) (.mul (.atom 9) (.atom 14)))
    (.mul (.lit (-192)) (.atom 11))))))
    (.mul (.atom 10) (.add (.mul (.mul (.lit (-192)) (.atom 2)) (.mul (.atom 10) (.mul (.atom 13) (.atom 14))))
    (.mul (.atom 0) (.add (.add (.mul (.lit (-384)) (.mul (.atom 9) (.atom 14)))
    (.mul (.lit (-96)) (.atom 11)))
    (.add (.mul (.lit (-32)) (powHW1j (.atom 10) 2))
    (.mul (.lit (768)) (.atom 12))))))))))))),
  (.add (.mul (.atom 10) (.add (.add (.mul (.lit (80)) (powHW1j (.atom 10) 4))
    (.mul (.atom 12) (.add (.mul (.lit (-768)) (.atom 12))
    (.mul (.lit (736)) (powHW1j (.atom 10) 2)))))
    (.mul (.atom 11) (.add (.mul (.lit (800)) (.atom 12))
    (.add (.mul (.lit (80)) (.atom 11))
    (.mul (.lit (160)) (powHW1j (.atom 10) 2)))))))
    (.mul (.atom 14) (.add (.mul (.atom 9) (.mul (.atom 10) (.add (.add (.mul (.lit (576)) (.atom 12))
    (.mul (.lit (-1056)) (.atom 11)))
    (.add (.mul (.lit (-672)) (powHW1j (.atom 10) 2))
    (.mul (.lit (-8064)) (.mul (.atom 9) (.atom 14)))))))
    (.mul (.atom 2) (.mul (.atom 13) (.add (.mul (.atom 2) (.mul (.atom 10) (.mul (.atom 13) (.mul (.atom 14) (.add (.add (.mul (.lit (-384)) (.atom 12))
    (.add (.mul (.lit (128)) (.atom 11))
    (.mul (.lit (128)) (powHW1j (.atom 10) 2))))
    (.mul (.atom 9) (.add (.mul (.lit (3840)) (.atom 1))
    (.mul (.lit (3712)) (.atom 14)))))))))
    (.mul (.atom 0) (.add (.add (.mul (powHW1j (.atom 10) 2) (.add (.mul (.lit (-512)) (.atom 12))
    (.add (.mul (.lit (112)) (powHW1j (.atom 10) 2))
    (.mul (.mul (.lit (-384)) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2))))))
    (.mul (.atom 11) (.add (.add (.mul (.lit (144)) (.atom 11))
    (.mul (.lit (256)) (powHW1j (.atom 10) 2)))
    (.add (.mul (.lit (-288)) (.atom 12))
    (.mul (.mul (.lit (-384)) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2)))))))
    (.mul (.atom 9) (.add (.mul (.atom 1) (.add (.mul (.lit (11520)) (.atom 12))
    (.add (.mul (.lit (-5760)) (powHW1j (.atom 10) 2))
    (.mul (.lit (-7680)) (.atom 11)))))
    (.mul (.atom 14) (.add (.add (.add (.mul (.lit (-2688)) (.atom 12))
    (.mul (.lit (3584)) (powHW1j (.atom 10) 2)))
    (.add (.mul (.lit (4224)) (.atom 11))
    (.mul (.mul (.lit (-6144)) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2)))))
    (.mul (.atom 9) (.add (.mul (.lit (27648)) (.atom 14))
    (.mul (.lit (92160)) (.atom 1)))))))))))))))),
  (.add (.add (.mul (.atom 0) (.mul (powHW1j (.atom 2) 3) (.mul (.atom 9) (.mul (powHW1j (.atom 13) 2) (.add (.mul (.lit (36864)) (powHW1j (.atom 10) 2))
    (.mul (.lit (24576)) (.atom 11)))))))
    (.mul (.atom 12) (.add (.add (.mul (.mul (.lit (-221184)) (.atom 0)) (.mul (powHW1j (.atom 2) 3) (.mul (.atom 9) (powHW1j (.atom 13) 2))))
    (.mul (powHW1j (.atom 10) 2) (.add (.mul (.lit (16)) (.atom 12))
    (.mul (.lit (-192)) (powHW1j (.atom 10) 2)))))
    (.mul (.atom 11) (.add (.mul (.lit (-48)) (.atom 12))
    (.add (.mul (.lit (-384)) (powHW1j (.atom 10) 2))
    (.mul (.lit (-192)) (.atom 11))))))))
    (.mul (.atom 14) (.add (.mul (.atom 2) (.mul (.atom 12) (.mul (.atom 13) (.add (.mul (.mul (.lit (960)) (.atom 2)) (.mul (.atom 11) (.mul (.atom 13) (.atom 14))))
    (.mul (.atom 10) (.add (.mul (.mul (.lit (960)) (.atom 2)) (.mul (.atom 10) (.mul (.atom 13) (.atom 14))))
    (.mul (.atom 0) (.add (.mul (.lit (48)) (.atom 11))
    (.add (.mul (.lit (48)) (powHW1j (.atom 10) 2))
    (.mul (.lit (-576)) (.atom 12)))))))))))
    (.mul (.atom 9) (.add (.add (.add (.add (.mul (.lit (-9984)) (.mul (powHW1j (.atom 9) 2) (powHW1j (.atom 14) 2)))
    (.mul (.atom 11) (.add (.mul (.lit (216)) (.atom 11))
    (.mul (.lit (-960)) (.mul (.atom 9) (.atom 14))))))
    (.mul (powHW1j (.atom 10) 2) (.add (.mul (.lit (-72)) (.atom 11))
    (.add (.mul (.lit (-480)) (powHW1j (.atom 10) 2))
    (.mul (.lit (8256)) (.mul (.atom 9) (.atom 14)))))))
    (.mul (.atom 12) (.add (.add (.mul (.lit (576)) (.atom 12))
    (.mul (.lit (-528)) (.atom 11)))
    (.add (.mul (.lit (-5472)) (powHW1j (.atom 10) 2))
    (.mul (.lit (-3840)) (.mul (.atom 9) (.atom 14)))))))
    (.mul (.atom 2) (.mul (.atom 13) (.add (.add (.mul (.mul (.lit (-589824)) (.atom 0)) (.mul (powHW1j (.atom 2) 2) (.mul (.atom 9) (.atom 13))))
    (.mul (.atom 10) (.add (.add (.mul (.lit (24576)) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 13) 2)))
    (.mul (.atom 4) (.add (.mul (.lit (3840)) (.atom 12))
    (.mul (.lit (256)) (powHW1j (.atom 10) 2)))))
    (.mul (.atom 0) (.mul (.atom 1) (.add (.mul (.lit (14016)) (powHW1j (.atom 10) 2))
    (.add (.mul (.lit (15936)) (.atom 11))
    (.mul (.lit (40320)) (.atom 12)))))))))
    (.mul (.atom 14) (.add (.mul (.atom 0) (.mul (.atom 10) (.add (.add (.mul (.lit (-640)) (powHW1j (.atom 10) 2))
    (.add (.mul (.lit (-1120)) (.atom 11))
    (.mul (.lit (14240)) (.atom 12))))
    (.mul (.atom 9) (.add (.mul (.lit (-19968)) (.atom 1))
    (.mul (.lit (-43328)) (.atom 14)))))))
    (.mul (.atom 2) (.mul (.atom 13) (.add (.add (.mul (.atom 1) (.add (.add (.mul (.lit (460800)) (.mul (.atom 1) (.atom 9)))
    (.mul (.lit (43008)) (.atom 12)))
    (.add (.mul (.lit (-4736)) (powHW1j (.atom 10) 2))
    (.mul (.lit (-8448)) (.atom 11)))))
    (.mul (.atom 14) (.add (.add (.add (.mul (.lit (10176)) (.atom 12))
    (.mul (.lit (-6688)) (powHW1j (.atom 10) 2)))
    (.add (.mul (.mul (.lit (6144)) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2)))
    (.mul (.lit (-4896)) (.atom 11))))
    (.mul (.atom 9) (.add (.mul (.lit (4608)) (.atom 1))
    (.mul (.lit (-55680)) (.atom 14)))))))
    (.mul (.atom 0) (.add (.add (.mul (.atom 5) (.add (.mul (.lit (4608)) (.atom 12))
    (.add (.mul (.lit (-6144)) (.mul (.atom 9) (.atom 14)))
    (.mul (.lit (-1536)) (.atom 11)))))
    (.mul (.atom 4) (.add (.mul (.lit (-18432)) (.atom 12))
    (.add (.mul (.lit (5376)) (.atom 11))
    (.mul (.lit (18432)) (.mul (.atom 9) (.atom 14)))))))
    (.mul (.atom 10) (.add (.mul (.atom 10) (.add (.mul (.lit (3328)) (.atom 4))
    (.mul (.lit (-1024)) (.atom 5))))
    (.mul (.atom 2) (.mul (.atom 13) (.mul (.atom 14) (.add (.mul (.lit (-9984)) (.atom 1))
    (.mul (.lit (6656)) (.atom 14)))))))))))))))))))))))⟩

noncomputable def outb : Split :=
 ⟨(.mul (.lit (64)) (.mul (powHW1j (.atom 2) 6) (powHW1j (.atom 14) 5))),
  (.add (.add (.mul (.atom 0) (.mul (.atom 4) (.add (.lit (-272))
    (.mul (.lit (1088)) (.atom 9)))))
    (.mul (.atom 1) (.add (.lit (-11128))
    (.mul (.lit (90592)) (.atom 9)))))
    (.mul (.atom 14) (.add (.add (.lit (-88))
    (.mul (.lit (272)) (.atom 11)))
    (.add (.mul (.lit (544)) (.atom 13))
    (.add (.mul (.lit (568)) (.atom 9))
    (.mul (.lit (2304)) (.atom 12))))))),
  (.mul (powHW1j (.atom 2) 6) (.mul (powHW1j (.atom 14) 3) (.add (.mul (.mul (.lit (18874368)) (.atom 0)) (.mul (.atom 2) (powHW1j (.atom 9) 2)))
    (.mul (powHW1j (.atom 14) 2) (.add (.add (.mul (.lit (13696)) (.atom 14))
    (.add (.mul (.lit (1449472)) (.atom 1))
    (.mul (.lit (17408)) (.mul (.atom 0) (.atom 4)))))
    (.mul (.atom 9) (.add (.add (.add (.mul (.lit (90112)) (.atom 14))
    (.mul (.lit (2859008)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (-8192)) (.atom 5))
    (.mul (.lit (94208)) (.atom 4)))))
    (.mul (.atom 9) (.add (.add (.mul (.lit (307200)) (.atom 14))
    (.mul (.lit (-1867776)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (-245760)) (.atom 5))
    (.mul (.lit (983040)) (.atom 4))))))))))))),
  (.mul (.lit (1920)) (.mul (powHW1j (.atom 2) 6) (powHW1j (.atom 14) 6))),
  (.mul (.lit (18432)) (.mul (powHW1j (.atom 2) 6) (powHW1j (.atom 14) 5))),
  (.mul (powHW1j (.atom 2) 6) (.mul (powHW1j (.atom 14) 6) (.add (.lit (4608))
    (.mul (.lit (3072)) (.atom 9)))))⟩

theorem passb : test ZeroBE.b lowb outb 4 1=true := by decide +kernel

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
