import Data2f
import NativeRows2f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

theorem eqs2f : ∀ i : Fin 304,
    dot2f (shiftW2e i) val2f (nr2f i) =
      16777216^i.val + 101*carry2f i := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
