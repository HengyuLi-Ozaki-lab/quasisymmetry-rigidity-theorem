import JetBJ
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
noncomputable def shape : Form65 :=
    (.add (.lit 1) (.mul (.atom 18) (.atom 10)))

noncomputable def liftII (j : ℕ) : Form65 :=
  if j=10 then (.mul rII shape) else
  if j=11 then (.mul (powHW1j rII 2) (.add (.mul (.atom 18) (.atom 11)) (.lit (-1)))) else
  if j=12 then (.mul (powHW1j rII 2) (.mul (.atom 18) (.atom 12))) else
  if j=9 then (.mul (.mul (powHW1j rII 2) (.mul (.atom 18) (.atom 9))) shape) else
  .atom j

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
