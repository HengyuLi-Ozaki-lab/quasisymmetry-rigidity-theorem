import Form93
import Variation91
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F} {s x x₀ ε z C Q : F}
variable {u d c e q : ResidueField O}

theorem correct93 (a : Variation91 O s x x₀ u d) (centre : x₀ = C*Q)
    (shift : x = ε*z) (low : Reduces O z 0) (rate : Reduces O (ε/s) e)
    (base : Reduces O (C/s) c) (val : Reduces O Q q) : d+c*q=0 := by
  have b := a.slope.add (base.mul val)
  have t := rate.mul low
  rw [mul_zero] at t
  rw [centre,shift,← mul_div_right_comm C Q s,← add_div,sub_add_cancel,mul_div_right_comm] at b
  exact b.unique t

end QSR.Integration.Ord.AxisField.Lower
