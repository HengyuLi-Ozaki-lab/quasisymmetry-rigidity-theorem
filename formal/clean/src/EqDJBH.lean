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


noncomputable def certDJ : Form65 :=
  (.add (.mul (.atom 10) (.add (.mul (.lit (-384)) (.atom 10))
    (.lit (1728))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (13824))
    (.mul (.atom 10) (.add (.lit (20064))
    (.mul (.atom 10) (.add (.lit (-8064))
    (.mul (.lit (240)) (.atom 10)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (70848))
    (.mul (.atom 10) (.add (.lit (38112))
    (.mul (.atom 10) (.add (.lit (-30144))
    (.mul (.lit (312)) (.atom 10)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (184992))
    (.mul (.atom 10) (.add (.lit (20208))
    (.mul (.atom 10) (.add (.lit (-41232))
    (.mul (.lit (-912)) (.atom 10)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (420672))
    (.mul (.atom 10) (.add (.lit (-126120))
    (.mul (.atom 10) (.add (.mul (.lit (-2712)) (.atom 10))
    (.lit (20448)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (1832160))
    (.mul (.atom 10) (.add (.lit (-1019928))
    (.mul (.atom 10) (.add (.mul (.lit (-2736)) (.atom 10))
    (.lit (134664)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (5094216))
    (.mul (.atom 10) (.add (.lit (-2344560))
    (.mul (.atom 10) (.add (.mul (.lit (-1200)) (.atom 10))
    (.lit (154800)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (7279488))
    (.mul (.atom 10) (.add (.lit (-2282784))
    (.mul (.atom 10) (.add (.mul (.lit (-192)) (.atom 10))
    (.lit (70392)))))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (5365128))
    (.mul (.atom 10) (.add (.lit (-989664))
    (.mul (.lit (11136)) (.atom 10)))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.lit (269568)) (.mul (.atom 9) (.atom 14)))
    (.add (.lit (1935504))
    (.mul (.lit (-157056)) (.atom 10)))))))))))))))))))))))))))))))

theorem okDJ : vanishes (subHW1j (D6 ZeroBE.g) (D6 fixJ)) certDJ=true := by decide +kernel

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
