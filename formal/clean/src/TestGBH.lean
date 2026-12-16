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

noncomputable def lowg : Triple :=
 ⟨(.add (.mul (.mul (.lit (576)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 10) (.mul (.atom 13) (.atom 14))))
    (.add (.mul (.lit (1728)) (.atom 12))
    (.mul (.lit (288)) (.atom 11)))),
  (.add (.mul (.atom 10) (.add (.mul (.lit (-864)) (.atom 12))
    (.add (.mul (.lit (240)) (.atom 11))
    (.mul (.lit (288)) (powHW1j (.atom 10) 2)))))
    (.mul (.atom 14) (.add (.mul (.lit (576)) (.mul (.atom 9) (.atom 10)))
    (.mul (.atom 0) (.mul (.atom 2) (.mul (.atom 13) (.add (.add (.mul (.lit (-288)) (.atom 11))
    (.mul (.lit (-384)) (powHW1j (.atom 10) 2)))
    (.mul (.atom 9) (.add (.mul (.lit (34560)) (.atom 1))
    (.mul (.lit (-1152)) (.atom 14))))))))))),
  (.add (.add (.add (.mul (.mul (.lit (-221184)) (.atom 0)) (.mul (powHW1j (.atom 2) 3) (.mul (.atom 9) (powHW1j (.atom 13) 2))))
    (.mul (powHW1j (.atom 10) 2) (.add (.mul (.lit (192)) (.atom 12))
    (.mul (.lit (-48)) (powHW1j (.atom 10) 2)))))
    (.mul (.atom 11) (.add (.mul (.lit (96)) (.atom 12))
    (.add (.mul (.lit (-96)) (powHW1j (.atom 10) 2))
    (.mul (.lit (-48)) (.atom 11))))))
    (.mul (.atom 14) (.add (.mul (.atom 9) (.add (.mul (.lit (1152)) (.atom 12))
    (.add (.mul (.lit (144)) (.atom 11))
    (.mul (.lit (-1440)) (powHW1j (.atom 10) 2)))))
    (.mul (.atom 2) (.mul (.atom 13) (.add (.add (.mul (.mul (.lit (96)) (.atom 2)) (.mul (.atom 11) (.mul (.atom 13) (.atom 14))))
    (.mul (.atom 10) (.add (.mul (.mul (.lit (96)) (.atom 2)) (.mul (.atom 10) (.mul (.atom 13) (.atom 14))))
    (.mul (.atom 0) (.add (.mul (.lit (48)) (.atom 11))
    (.add (.mul (.lit (48)) (powHW1j (.atom 10) 2))
    (.mul (.lit (-96)) (.atom 12))))))))
    (.mul (.atom 9) (.add (.mul (.atom 10) (.add (.mul (.lit (2304)) (.atom 4))
    (.mul (.lit (-8064)) (.mul (.atom 0) (.atom 1)))))
    (.mul (.atom 14) (.add (.mul (.lit (6144)) (.mul (.atom 0) (.atom 10)))
    (.mul (.atom 2) (.mul (.atom 13) (.add (.add (.mul (.lit (29952)) (.atom 1))
    (.mul (.lit (3072)) (.atom 14)))
    (.mul (.atom 0) (.add (.mul (.lit (-18432)) (.atom 4))
    (.mul (.lit (4608)) (.atom 5)))))))))))))))))⟩

noncomputable def outg : Split :=
 ⟨(.mul (.lit (16)) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 3))),
  (.add (.add (.mul (.atom 0) (.mul (.atom 4) (.add (.lit (-288))
    (.mul (.lit (1152)) (.atom 9)))))
    (.mul (.atom 1) (.add (.lit (-7488))
    (.mul (.lit (64512)) (.atom 9)))))
    (.mul (.atom 14) (.add (.add (.lit (-360))
    (.mul (.lit (288)) (.atom 11)))
    (.add (.mul (.lit (576)) (.atom 13))
    (.add (.mul (.lit (1728)) (.atom 12))
    (.mul (.lit (2736)) (.atom 9))))))),
  (.mul (powHW1j (.atom 2) 4) (.mul (.atom 14) (.add (.mul (.mul (.lit (884736)) (.atom 0)) (.mul (.atom 2) (.atom 9)))
    (.mul (powHW1j (.atom 14) 2) (.add (.add (.mul (.lit (5760)) (.atom 14))
    (.add (.mul (.lit (119808)) (.atom 1))
    (.mul (.lit (4608)) (.mul (.atom 0) (.atom 4)))))
    (.mul (.atom 9) (.add (.add (.mul (.lit (9216)) (.atom 14))
    (.mul (.lit (-119808)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (-18432)) (.atom 5))
    (.mul (.lit (73728)) (.atom 4))))))))))),
  (.lit (0)),
  (.lit (0)),
  (.lit (0))⟩

theorem passg : test ZeroBE.g lowg outg 2 1=true := by decide +kernel

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
