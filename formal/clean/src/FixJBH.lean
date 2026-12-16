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


noncomputable def fixJ : Form65 :=
  (.mul (powHW1j (.atom 9) 5) (.mul (powHW1j (.atom 14) 5) (.add (.add (.lit (42048))
    (.add (.mul (.lit (-96720)) (.atom 12))
    (.mul (.lit (-96720)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (238560))
    (.add (.mul (.lit (-318312)) (.atom 12))
    (.mul (.lit (-318312)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (202992))
    (.add (.mul (.lit (-332952)) (.atom 12))
    (.mul (.lit (-332952)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-1536))
    (.add (.mul (.lit (-145584)) (.atom 12))
    (.mul (.lit (-145584)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-51840))
    (.mul (.lit (-13440)) (.mul (.atom 9) (.atom 14))))
    (.add (.mul (.lit (-23040)) (.atom 12))
    (.mul (.lit (-23040)) (.atom 10))))))))))))))))))

theorem orderJ : check dblBB 9 0 9 fixJ=true := by decide +kernel

theorem orderDJ : check dblBB 9 0 9 (D6 fixJ)=true := by decide +kernel

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
