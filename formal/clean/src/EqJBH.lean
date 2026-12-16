import FixJBH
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


noncomputable def certJ : Form65 :=
  (.add (.mul (.atom 10) (.add (.mul (.lit (-48)) (.atom 10))
    (.lit (288))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (1152))
    (.mul (.atom 10) (.add (.mul (.lit (-312)) (.atom 10))
    (.lit (912)))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (2304))
    (.mul (.atom 10) (.add (.mul (.lit (-480)) (.atom 10))
    (.lit (144)))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (2784))
    (.mul (.atom 10) (.add (.mul (.lit (-24)) (.atom 10))
    (.lit (120)))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (9744))
    (.mul (.atom 10) (.add (.lit (-3060))
    (.mul (.lit (576)) (.atom 10)))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (59760))
    (.mul (.atom 10) (.add (.lit (-14388))
    (.mul (.lit (480)) (.atom 10)))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (105000))
    (.mul (.atom 10) (.add (.lit (-14664))
    (.mul (.lit (96)) (.atom 10)))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.lit (13248)) (.mul (.atom 9) (.atom 14)))
    (.add (.lit (65808))
    (.mul (.lit (-3840)) (.atom 10)))))))))))))))))))))))))

theorem okJ : vanishes (subHW1j ZeroBE.g fixJ) certJ=true := by decide +kernel

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
