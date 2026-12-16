import FieldR1D
import Core1D
import HeadJ1D
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 640000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC


private theorem denominator (a c l D A n w t f U : K) (nc : c≠0) :
    48*c^2*(U+adj c l D (A/(2*c))
      ((2*c^2*(A/(2*c))*l+2*c^2*l^2+c^2*n-4*c*(A/(2*c))*D-5*c*D*l-2*c*a*l+6*D*a)/(2*c))
      w t f) =
    24*(2*c^2*(U+(2*c-w^2)*t^2-8*w*f*t+(-4*c*l+2*D)*t)+3*c*A*(w^2+c)*t+
        2*c*(12*c*l-7*D)*f*w-A*(-c*l+2*D)*w^2+
        c*(c*A*l+2*c^2*l^2+c^2*n-2*A*D-5*c*D*l-2*c*a*l+6*D*a)) := by
  let F := A/(2*c)
  let J := (2*c^2*F*l+2*c^2*l^2+c^2*n-4*c*F*D-5*c*D*l-2*c*a*l+6*D*a)/(2*c)
  have q := div_mul_cancel₀ A (mul_ne_zero (show (2:K) ≠ 0 by norm_num) nc)
  have u := div_mul_cancel₀ (2*c^2*F*l+2*c^2*l^2+c^2*n-4*c*F*D-5*c*D*l-2*c*a*l+6*D*a)
       (mul_ne_zero (show (2:K) ≠ 0 by norm_num) nc)
  change 48*c^2*(U+adj c l D F J w t f) = _
  change F*(2*c)=A at q
  change J*(2*c)=_ at u
  unfold adj
  have r := div_mul_cancel₀ ((12*c*l-7*D)*f*w) nc
  have s := div_mul_cancel₀ (F*(-c*l+2*D)*w^2) nc
  linear_combination 48*c*r-48*c*s+24*c*u+
    24*(3*c*(w^2+c)*t-(-c*l+2*D)*w^2+c*(c*l-2*D))*q

theorem fromJ (r : Remaining) (rows : FieldRows h r) (s : Solo m r) (g : Good h O r)
    (v : Late h O r) :
    Reduces O (k h^2*((X h-W h)*(3*(X h-W h)-W h)) +
      adjoint (algebraMap ℂ K) m r (W h) (torque h) (δ (torque h))) 0 := by
  have p := obtainedJ r rows s g v
  unfold Small at p
  rw [readtopJ1] at p
  refine unscale g.co (48*(cst m)^2) (mul_ne_zero (by norm_num) (pow_ne_zero _ (nc m))) ?_
  have a := (map_ne_zero (algebraMap ℂ K)).mpr (na m)
  have b := (map_ne_zero (algebraMap ℂ K)).mpr (nb m)
  convert p using 1
  simp only [adjoint,offset,moment,force,cst,evalInc,q68,map_add,map_mul,map_ofNat,map_sub,map_div₀,map_pow]
  rw [denominator _ _ _ _ _ _ _ _ _ _ (mul_ne_zero a b)]
  ring

end QSR.Integration.Ord.AxisField.Lower.Bounded1
