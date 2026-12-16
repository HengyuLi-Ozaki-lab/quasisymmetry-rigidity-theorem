import Left55
import Check56
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

open Lower.Left QSR.Projection QSR.Projection.Gauged

noncomputable def high56 : K :=
  12 * δ (k h)^3 * δ^[2] (j h) * (k h)⁻¹ +
  30 * δ (k h) * δ^[2] (j h) * δ^[2] (k h) +
  12 * δ (k h)^2 * δ^[3] (j h)

theorem head_read : read55 h r head56 = high56 h := rfl

theorem angular_read : read55 h r angular56 = angularA h r := rfl

theorem hstar_read (rows : FieldRows h r) :
    read55 h r (hStar56 L376 L1227) = 0 := by
  have hp := (row2_0 h r).value.symm.trans (rows.1 ())
  have hy := (row3_2 h r).value.symm.trans (rows.2.1 ())
  change read55 h r L1227 - (k h)^2 * δ (δ (read55 h r L376)) / 6 +
    (fr h r).a * j h * (k h)^2 * δ (read55 h r L376) / 6 = 0
  rw [hp,hy,map_zero,map_zero,mul_zero,mul_zero,zero_div,sub_zero,zero_add]

theorem read_error (rows : FieldRows h r) :
    read55 h r remainder56 + high56 h =
    δ (δ (GY h r)) + δ (middleY h r) + Cubic.Y0 δ (fr h r) (g h r) (Third.p h r)
       - δ (angularA h r) := by
  change read55 h r (hStar56 L376 L1227) - δ (read55 h r angular56) - read55 h r head56 +
    high56 h = _
  rw [head_read,angular_read,hstar_read h r rows,sub_add_cancel,
    (measured_no_fifth h r rows).2.2.2]


end QSR.Integration.Ord.AxisField.Fast
