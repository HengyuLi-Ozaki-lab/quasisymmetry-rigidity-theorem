import FixQBH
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


noncomputable def certQ : Form65 :=
  (.add (.mul (.lit (8)) (.atom 10))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (176))
    (.mul (.lit (32)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (408))
    (.mul (.lit (84)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (320))
    (.mul (.lit (12)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (389))
    (.mul (.lit (-98)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (1181))
    (.mul (.lit (-68)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.lit (284)) (.mul (.atom 9) (.atom 14)))
    (.add (.lit (1140))
    (.mul (.lit (-18)) (.atom 10))))))))))))))))))))))

theorem okQ : vanishes (subHW1j gapQ fixQ) certQ=true := by decide +kernel

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
