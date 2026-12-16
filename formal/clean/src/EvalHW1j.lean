import ScaleHW1j
import FormsHW1j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3400000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
theorem polyHW1j_eval (σ : ℕ → K) : polyHW1j.eval σ =
    normalHW1j (σ 2) (σ 3) (σ 4) (σ 1) (σ 5) (σ 6) (σ 7) (σ 8) (σ 14) (σ 15) (σ 16) (σ 17) (σ 18) (σ 19) (σ 20) (σ 21) (σ 9) (σ 13) (eHW1j.eval σ) 1 (σ 10) (σ 11) (σ 12) (U0HW1j.eval σ) (U1HW1j.eval σ) (U2HW1j.eval σ) (U3HW1j.eval σ) := by
  simp only [normalHW1j,polyHW1j,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]

end QSR.Integration.Ord.AxisField.Lower