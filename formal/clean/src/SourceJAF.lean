import TailJAF
import SourceHAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LastAF
open FaceZ





variable {F : Type} [Field F] [CharZero F] {w x d t : F}

noncomputable def J0 {F : Type} [Field F] (a b l p q r Kp m0 m1 m2 f0 f1 f2 f3 : F) := (-152*Kp*a^3*b + 96*a^3*b^2*l^2 + 144*a^3*b*l*p + 272*a^3*b*l - 288*a^3*f0 + 768*a^3*m0 - 672*a^3*p - 1920*a^3 - 360*a^2*b^2*l*r + 96*a^2*b*f2 - 192*a^2*b*m2 + 48*a^2*b*p*r - 120*a^2*b*q^2 + 432*a^2*b*r)/(16*a^2)

noncomputable def J1 {F : Type} [Field F] (a b l p q r Kp m0 m1 m2 f0 f1 f2 f3 : F) := (-612*a^2*b*l*q + 288*a^2*f1 - 864*a^2*m1 - 144*a^2*p*q + 216*a^2*q - 288*a*b*f3 + 288*a*b*q*r)/(16*a^2)

noncomputable def J2 {F : Type} [Field F] (a b l p q r Kp m0 m1 m2 f0 f1 f2 f3 : F) := (392*Kp*a^2/3 + 108*a^2*b*l^2 - 480*a^2*l*p - 4472*a^2*l/3 + 240*a*b*l*r - 192*a*f2 + 768*a*m2 + 192*a*p*r + 24*a*q^2 + 384*a*r - 144*b*r^2)/(16*a^2)

theorem sourceJ {a b l p q r Kp m0 m1 m2 f0 f1 f2 f3 : F} (h2 : t^2= -1)
    (hx : x=2/3*w) (hd : d= -(2/3)*(a*b+w^2)) (na : a≠0) :
    t*formJ a b l p q r w x d t (t*x) (t*(d+x^2)) Kp m0 m1 m2 f0 f1 f2 f3= 16*a^2*(J0 a b l p q r Kp m0 m1 m2 f0 f1 f2 f3+J1 a b l p q r Kp m0 m1 m2 f0 f1 f2 f3*w+J2 a b l p q r Kp m0 m1 m2 f0 f1 f2 f3*w^2) := by
  have h2 : t^2+1=0 := by simp [h2]
  rw [hx,hd]
  unfold formJ J0 J1 J2
  have nd : 16*a^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ na)
  rw [splitSource nd]
  linear_combination (152*Kp*a^3*b - 392*Kp*a^2*w^2/3 - 96*a^3*b^2*l^2 - 144*a^3*b*l*p + 952*a^3*b*l*t^2 - 272*a^3*b*l + 288*a^3*f0 - 768*a^3*m0 - 1632*a^3*p*t^2 + 672*a^3*p + 3072*a^3*t^4 - 1248*a^3*t^2 + 1920*a^3 + 360*a^2*b^2*l*r - 96*a^2*b*f2 - 108*a^2*b*l^2*w^2 + 612*a^2*b*l*q*w + 192*a^2*b*m2 - 48*a^2*b*p*r + 120*a^2*b*q^2 + 816*a^2*b*r*t^2 - 432*a^2*b*r - 288*a^2*f1*w + 480*a^2*l*p*w^2 - 1104*a^2*l*t^2*w^2 + 4472*a^2*l*w^2/3 + 864*a^2*m1*w + 144*a^2*p*q*w + 984*a^2*q*t^2*w - 216*a^2*q*w + 288*a*b*f3*w - 240*a*b*l*r*w^2 - 288*a*b*q*r*w + 192*a*f2*w^2 - 768*a*m2*w^2 - 192*a*p*r*w^2 - 24*a*q^2*w^2 - 384*a*r*w^2 + 144*b*r^2*w^2)*h2

end LastAF
end QSR.Integration.Ord.AxisField.Lower
