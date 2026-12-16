import PaceBJ
import BodyFBJ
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
theorem rateF : check (fun j => if j=13 ∨ j=18 then 2 else 0) 13 2 2
    (subHW1j (mapForm pace bodyF) (.mul (powHW1j (.atom 13) 2) kickF))=true :=
  by decide +kernel

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
