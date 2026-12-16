import BodyFBJ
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
noncomputable def facBJF : Form65 :=
    (.mul (.lit (-1327104)) (.mul (.atom 0) (.mul (powHW1j (.atom 2) 7) (powHW1j (.atom 14) 7))))

noncomputable def faceBJF : Form65 :=
    (.mul (subHW1j (.mul (.lit (149)) (.mul (.atom 9) (.atom 14))) (.mul (.lit (412)) (.atom 12))) (subHW1j (.mul (.lit (2)) (.mul (.atom 9) (.atom 14))) (.atom 12)))

theorem firstF : exactBF (subHW1j (mapForm midway bodyF) (.mul facBJF faceBJF))=true :=
  by decide +kernel
theorem finalF : exactBF (subHW1j (row bodyF kickF) handF)=true :=
  by decide +kernel

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
