import Mask2f
import Data2f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

theorem inv_bound2f : ∀ i : Fin 304, valid2f (inv2f i) 256 = true := by decide +kernel
theorem carry_bound2f : ∀ i : Fin 304, valid2f (carry2f i) 65536 = true := by decide +kernel

theorem val_bound2f (m : MonW2e) (l : ℕ) : dig2f (val2f m) l < 256 := by
  unfold val2f
  split
  · simp [dig2f]
  · exact mask2f _ _ (inv_bound2f _) l

end QSR.Integration.Ord.AxisField.Lower
