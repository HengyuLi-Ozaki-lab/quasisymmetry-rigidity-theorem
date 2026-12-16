import BodyBBJ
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
noncomputable def facBJB : Form65 :=
    (.mul (.lit (-256)) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 4)))

noncomputable def faceBJB : Form65 :=
    (.add (.mul (.lit (4)) (.atom 10))
    (.atom 11))

theorem firstB : exactBF (subHW1j (mapForm first bodyB) (.mul facBJB faceBJB))=true :=
  by decide +kernel
theorem finalB : exactBF (subHW1j (row bodyB kickB) handB)=true :=
  by decide +kernel

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
