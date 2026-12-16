import Check135
import Leading135
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 990000000
set_option maxRecDepth 190000


noncomputable def H135 : Form65 :=
  let x := Form65.atom 12
  .add c134 (.mul (.mul (.lit 30) (.atom 1)) (.mul (.mul x x) (.atom 13)))

noncomputable def tx135 : Form65 :=
  let x := Form65.atom 12
  let Z := Form65.atom 13
  .add (.add (.lit 1) (.mul (.lit 4) x))
    (.add (.mul (.lit 32) Z) (.mul (.mul (.lit 60) (.atom 1)) (.mul x Z)))

noncomputable def Z135 : Form65 :=
  .add (.mul (.lit 2) (diff131 drive131 H135)) (.mul (.mul (.lit (-1)) tx135)
    (.add (.mul (.lit 2) rowP131) (.mul (.lit (-1)) rowS131)))

theorem testH135 : check135 1 3 true (.add targetH131
    (.mul (.lit (-1)) (.mul (.mul (.atom 1) (.atom 1)) H135))) = true := by decide +kernel
theorem testI135 : check135 3 0 true
    (.add H135 (.mul (.lit (-1)) init135)) = true := by decide +kernel
theorem testL135 : check135 3 1 true
    (.add Z135 (.mul (.lit (-1)) last135)) = true := by decide +kernel
theorem testX135 : check135 2 0 false tx135 = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
