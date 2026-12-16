import Small0w

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fast0w
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 240000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

variable {w x : ResidueField O}

theorem compactRed (r : Remaining) (rows : FieldRows h r) (g : TangentT1 h O)
    (co : ConstantsIn O) (sk : Reduces O (k h)⁻¹ 0) (mt : FaceZ.torque h∈O)
    (rw : Reduces O (W h) w) (rx : Reduces O (X h) x) :
    compact (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ))
      (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) w x = 0:= by
  have s := smulW1f sk mt
  rw [mul_comm,←div_eq_mul_inv] at s
  exact compactSmall r rows g co sk s rw rx

end QSR.Integration.Ord.AxisField.Lower.Fast0w
