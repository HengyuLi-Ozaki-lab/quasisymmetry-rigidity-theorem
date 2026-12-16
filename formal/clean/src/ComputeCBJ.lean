import BodyCBJ
import PaceBJ
import HandsBJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB
noncomputable def facBJC : Form65 :=
    (.mul (.lit (663552)) (.mul (powHW1j (.atom 2) 6) (powHW1j (.atom 14) 6)))

noncomputable def faceBJC : Form65 :=
    (.mul (subHW1j (.mul (.lit (5)) (.mul (.atom 9) (.atom 14))) (.mul (.lit (16)) (.atom 12))) (subHW1j (.mul (.lit (2)) (.mul (.atom 9) (.atom 14))) (.atom 12)))

theorem firstC : exactBF (subHW1j (mapForm midway bodyC) (.mul facBJC faceBJC))=true :=
  by decide +kernel
theorem finalC : exactBF (subHW1j (row bodyC kickC) handC)=true :=
  by decide +kernel

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
