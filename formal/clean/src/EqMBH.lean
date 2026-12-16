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


noncomputable def certM : Form65 :=
  (.mul (.atom 9) (.mul (.atom 14) (.add (.lit (-2))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.lit (1))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.lit (-1))
    (.mul (.lit (3)) (.mul (powHW1j (.atom 9) 2) (powHW1j (.atom 14) 2))))))))))))

theorem okM : vanishes (subHW1j gapM fixM) certM=true := by decide +kernel

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
