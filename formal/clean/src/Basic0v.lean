import Read0v
import Final0u
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace Equal0v
open FaceZ




open Time0u

theorem staticRadial {F : Type} [Field F] [CharZero F] {a b l p q r x w t : F}
    (na : a≠0) (sq : w^2= -(a*b))
    (eq : radial a b l p q r x 0 w + corrR a b w x t (t*x) (t*x^2) = 0) :
    b*(a*p-b*r-q*w)+2*w*x+2*t^2*w*(4*x-w)=0 := by
  unfold FaceZ.radial corrR at eq
  apply mul_left_cancel₀ (mul_ne_zero (show (6:F)≠0 by norm_num) na)
  linear_combination eq - (a*b*l-4*a-4*a*p+2*b*r+4*a*t^2)*sq

theorem staticOdd {F : Type} [Field F] {a b x w t : F}
    (sq : w^2= -(a*b)) (eq : corrH a b w x 0 t (t*x) (t*x^2) = 0) :
    t*(x-w)*(2*t^2*w+9*x-4*w)=0 := by
  unfold corrH at eq
  linear_combination eq - (-4*t^3 + 2*t)*sq

variable {co : ConstantsIn O} {w x t : ResidueField O}

theorem derivative (u : Base h O co w) (rx : Reduces O (X h) x)
    {z : K} (mz : z∈intrinsic h) (rz : Reduces O (z/k h) t) :
    Reduces O (δ z/k h) (t*x) := by
  have m : z/k h∈intrinsic h := div_mem mz (intrinsic_jets h 0).1
  have d := (u.still _ m (as_member rz)).add (rz.mul rx)
  rw [zero_add] at d
  have eq : δ (z/k h)+z/k h*X h=δ z/k h := by
    have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
    simp only [X,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul]
    field_simp
    ring
  rw [eq] at d
  exact d

end Equal0v
end QSR.Integration.Ord.AxisField.Lower
