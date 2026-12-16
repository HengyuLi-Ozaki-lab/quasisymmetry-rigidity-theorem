import Full0w
import Values0w
import Final0v
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fast0w
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

variable {w x d e t f j o : ResidueField O}

theorem fullRed (r : Remaining) (rows : FieldRows h r) (g : TangentT1 h O)
    (co : ConstantsIn O) (sk : Reduces O (k h)⁻¹ 0)
    (rw : Reduces O (W h) w)
    (rx : Reduces O (X h) x)
    (rd : Reduces O (δ (X h)) d)
    (re : Reduces O (δ (δ (X h))) e)
    (rt : Reduces O (torque h/k h) t)
    (rf : Reduces O (δ (torque h)/k h) f)
    (rj : Reduces O (δ (δ (torque h))/k h) j)
    (ro : Reduces O (δ (δ (δ (torque h)))/k h) o) :

    allShape (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ))
      (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ))
      w x d e t f j o = 0 := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have z : (k h)⁻¹*1*k h=1 := by rw [mul_one,inv_mul_cancel₀ nk]
  have b := SmallAB.physical r g co (as_member rw) sk O.one_mem z (q:=1)
    (by rw [pow_one,mul_one,←div_eq_inv_mul];exact as_member rt)
  have p := (runCode_spec h r codeFull).plus
    (((PackT.Correct.atom (symbolW0q h r) 2).mul (dualCorrect r rows)).neg)
  rw [mul_zero,neg_zero,add_zero] at p
  have h0 := b.transfer p testFull
  rw [one_pow,mul_one] at h0
  change Reduces O ((k h)⁻¹^4*(k h^4*readW0q h r (allCode.term source))) 0 at h0
  rw [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ nk)] at h0
  exact (allRed r co rw rx rd re rt rf rj ro).unique h0

end QSR.Integration.Ord.AxisField.Lower.Fast0w
