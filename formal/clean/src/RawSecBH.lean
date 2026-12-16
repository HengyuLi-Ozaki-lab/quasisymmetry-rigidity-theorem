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



noncomputable def certRawP : Form65 :=
  (.mul (powHW1j (.atom 2) 2) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 14) 3) (.add (.lit (-64))
    (.mul (.lit (-32)) (.mul (.atom 9) (.atom 14)))))))

theorem okRawP : vanishes lhsP certRawP=true := by decide +kernel



noncomputable def certRawH : Form65 :=
  (.mul (.atom 0) (.mul (powHW1j (.atom 2) 3) (.mul (.atom 9) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (4608)) (.atom 10))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (59904))
    (.mul (.lit (18432)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (145152))
    (.mul (.lit (21888)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.lit (23040)) (.mul (.atom 9) (.atom 14)))
    (.add (.lit (103680))
    (.mul (.lit (6912)) (.atom 10)))))))))))))))))

theorem okRawH : vanishes lhsH certRawH=true := by decide +kernel



noncomputable def certRawG : Form65 :=
  (.mul (powHW1j (.atom 2) 4) (.mul (.atom 9) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.atom 10) (.add (.lit (-6144))
    (.mul (.lit (9216)) (.atom 10))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-78848))
    (.mul (.atom 10) (.add (.mul (.lit (35328)) (.atom 10))
    (.lit (114688)))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-186880))
    (.mul (.atom 10) (.add (.mul (.lit (43008)) (.atom 10))
    (.lit (265728)))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (73728))
    (.mul (.atom 10) (.add (.mul (.lit (13824)) (.atom 10))
    (.lit (201728)))))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.lit (52224)) (.mul (.atom 9) (.atom 14)))
    (.add (.lit (178176))
    (.mul (.lit (49152)) (.atom 10)))))))))))))))))))

theorem okRawG : vanishes lhsG certRawG=true := by decide +kernel

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
