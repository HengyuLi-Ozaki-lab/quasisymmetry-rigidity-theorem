import PointBH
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


noncomputable def fixM : Form65 :=
  (.mul (powHW1j (.atom 9) 5) (.mul (powHW1j (.atom 14) 5) (.add (.lit (4))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.mul (.lit (-2)) (.mul (.atom 9) (.atom 14)))
    (.lit (8)))
    (.add (.mul (.lit (-4)) (.atom 12))
    (.mul (.lit (-4)) (.atom 10)))))))))

theorem orderM : check dblBB 9 0 9 fixM=true := by decide +kernel

theorem orderDM : check dblBB 9 0 9 (D6 fixM)=true := by decide +kernel

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
