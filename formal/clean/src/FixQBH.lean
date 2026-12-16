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


noncomputable def fixQ : Form65 :=
  (.mul (powHW1j (.atom 9) 5) (.mul (powHW1j (.atom 14) 5) (.add (.add (.lit (804))
    (.add (.mul (.lit (-2278)) (.atom 12))
    (.mul (.lit (-2278)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (4578))
    (.add (.mul (.lit (-6012)) (.atom 12))
    (.mul (.lit (-6012)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (1950))
    (.add (.mul (.lit (-4256)) (.atom 12))
    (.mul (.lit (-4256)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-1192))
    (.mul (.lit (-496)) (.mul (.atom 9) (.atom 14))))
    (.add (.mul (.lit (-868)) (.atom 12))
    (.mul (.lit (-868)) (.atom 10)))))))))))))))

theorem orderQ : check dblBB 9 0 9 fixQ=true := by decide +kernel

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
