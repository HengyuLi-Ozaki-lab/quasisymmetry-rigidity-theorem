import BodyGBJ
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
noncomputable def facBJG : Form65 :=
    (.mul (.lit (-1152)) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2)))

noncomputable def faceBJG : Form65 :=
    (.add (.atom 10)
    (.add (.atom 11)
    (.mul (.lit (6)) (.atom 12))))

theorem firstG : exactBF (subHW1j (mapForm first bodyG) (.mul facBJG faceBJG))=true :=
  by decide +kernel
theorem finalG : exactBF (subHW1j (row bodyG kickG) handG)=true :=
  by decide +kernel

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
