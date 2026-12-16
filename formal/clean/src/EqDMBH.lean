import FixMBH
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


noncomputable def certDM : Form65 :=
  (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-28))
    (.mul (.lit (2)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-58))
    (.mul (.lit (-7)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-10))
    (.mul (.lit (6)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-26))
    (.atom 10))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (78))
    (.mul (.lit (-20)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.lit (54)) (.mul (.atom 9) (.atom 14)))
    (.add (.lit (150))
    (.mul (.lit (-9)) (.atom 10)))))))))))))))))))))

theorem okDM : vanishes (subHW1j gapD (D6 fixM)) certDM=true := by decide +kernel

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
