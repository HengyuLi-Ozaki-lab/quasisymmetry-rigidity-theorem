import PivotBG
import OrderPBG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
noncomputable def tenMP : Form65 :=
    (.add (.add (.mul (.lit (-4)) (.mul (.atom 9) (.atom 14)))
    (.lit (-4)))
    (.mul (.atom 13) (.add (.mul (.mul (.lit (32)) (.mul (.atom 0) (.atom 1))) (.mul (.atom 2) (.mul (.atom 9) (.atom 14))))
    (.mul (.mul (.lit (128)) (.mul (.atom 0) (powHW1j (.atom 2) 3))) (.mul (powHW1j (.atom 9) 2) (.mul (.atom 13) (.atom 14)))))))

noncomputable def sum10P : Form65 :=
    (.mul tenMP gap10M)

noncomputable def z10P : Form65 :=
    (.add (.mul (.mul (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 9) 2)) (.mul (powHW1j (.atom 13) 2) (.mul (.atom 14) (.add (.add (.add (.mul (.lit (-512)) (.atom 10))
    (.lit (512)))
    (.mul (.atom 12) (.lit (-512))))
    (.mul (.atom 13) (.mul (.atom 0) (.mul (.atom 2) (.add (.mul (.mul (.lit (65536)) (powHW1j (.atom 2) 2)) (.mul (.atom 9) (.atom 13)))
    (.mul (.atom 14) (.add (.mul (.lit (5120)) (.mul (.atom 1) (.atom 9)))
    (.lit (512)))))))))))) jetGap0)
    (.add (.mul (.add (.mul (.mul (.lit (-8192)) (.mul (.atom 0) (powHW1j (.atom 2) 5))) (.mul (powHW1j (.atom 9) 3) (.mul (powHW1j (.atom 13) 4) (.atom 14))))
    (.mul (.mul (.lit (256)) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 13) 2) (.atom 14))))) jetGap1)
    (.mul (.lit (0)) jetGap2)))

noncomputable def combo10P : Form65 :=
    (.add sum10P
    z10P)

noncomputable def big10P : Form65 :=
    (.mul (.lit (1)) rawPBG)

noncomputable def lead10P : Form65 :=
    (.mul (.lit (2)) (.mul (.atom 14) factorP))

open CutBB

noncomputable def tape10P : Tape :=
  .add (.pair tenMP gap10M) (.term z10P)

theorem Shear8.clear10P {σ : ℕ → K} (a : Shear8 σ) : z10P.eval σ=0 := by
  unfold z10P
  apply a.zeta

end QSR.Integration.Ord.AxisField.Lower.OriginAS
