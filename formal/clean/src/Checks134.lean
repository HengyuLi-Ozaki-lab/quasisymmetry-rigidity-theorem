import Mask134
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 990000000
set_option maxRecDepth 190000


noncomputable def c134 : Form65 :=
  .add (.mul (.atom 13) (.add (.lit 11) (.mul (.lit 32) (.atom 12))))
    (.mul (.atom 12) (.add (.lit 1) (.mul (.lit 2) (.atom 12))))
noncomputable def scalar134 : Form65 :=
  .add (.atom 12) (.mul (.add (.mul (.lit 22) (.atom 14)) (.lit 1)) (.atom 13))
noncomputable def left134 : Form65 :=
  .add (.lit 1) (.mul (.lit (-1)) (.mul (.atom 1) (.atom 14)))
noncomputable def right134 : Form65 :=
  .add (.lit 1) (.add (.mul (.lit 4) (.atom 12)) (.mul (.lit 32) (.atom 13)))
noncomputable def tailH134 : Form65 :=
  .add targetH131 (.mul (.lit (-1)) (.mul (.mul (.atom 1) (.atom 1)) c134))
noncomputable def close134 : Form65 :=
  .add (.mul left134
    (.add (.mul (.lit 2) (diff131 drive131 c134))
      (.add (.mul (.lit (-1)) (.mul (.atom 1) scalar134))
        (.mul (.mul (.lit (-2)) right134) rowP131)))) (.mul right134 rowS131)

theorem checkC134 : check134 1 close134 = true := by decide +kernel
theorem checkH134 : check134 3 tailH134 = true := by decide +kernel
theorem checkP134 : check134 3 (.add fullP133 (.mul (.lit (-1)) rowP131)) = true := by decide +kernel
theorem checkM134 : check134 3 (.add fullH133 (.mul (.lit (-1)) rowM131)) = true := by decide +kernel
theorem checkN134 : check134 3 (.add fullG133 (.mul (.lit (-1)) rowN131)) = true := by decide +kernel
theorem first134 : check134 3 first131 = true := by decide +kernel
theorem second134 : check134 3 second131 = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower

