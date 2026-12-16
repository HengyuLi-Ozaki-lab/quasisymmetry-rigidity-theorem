import TailHAF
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

noncomputable def H0 {F : Type} [Field F] (a b l p q r Kp m0 m1 m2 f0 f1 f2 f3 : F) := (3*Kp*a^3*b - 2*a^3*b^2*l^2 - 2*a^3*b*l*p + 3*a^3*b*l + 12*a^3*f0 - 32*a^3*m0 - 60*a^3 + 8*a^2*b^2*l*r - 4*a^2*b*f2 + 8*a^2*b*m2 + 5*a^2*b*q^2 - 4*a^2*b*r - 4*a*b^2*r^2)/(4*a^2)

noncomputable def H1 {F : Type} [Field F] (a b l p q r Kp m0 m1 m2 f0 f1 f2 f3 : F) := (12*a^2*b*l*q - 12*a^2*f1 + 36*a^2*m1 + 6*a^2*p*q + 12*a^2*q + 12*a*b*f3 - 18*a*b*q*r)/(4*a^2)

noncomputable def H2 {F : Type} [Field F] (a b l p q r Kp m0 m1 m2 f0 f1 f2 f3 : F) := (-Kp*a^2 - 2*a^2*b*l^2 + 10*a^2*l*p + 25*a^2*l - 4*a*b*l*r + 8*a*f2 - 32*a*m2 - 12*a*p*r - a*q^2 - 28*a*r + 8*b*r^2)/(4*a^2)

theorem splitSource {z : F} (nz : z ≠ 0) (s p q w : F) :
    z*(s/z+p/z*w+q/z*w^2) = s+p*w+q*w^2 := by
  field_simp

theorem sourceH {a b l p q r Kp m0 m1 m2 f0 f1 f2 f3 : F} (h2 : t^2= -1)
    (hx : x=2/3*w) (hd : d= -(2/3)*(a*b+w^2)) (na : a≠0) :
    formH a b l p q r w x d t (t*x) (t*(d+x^2)) Kp m0 m1 m2 f0 f1 f2 f3= (H0 a b l p q r Kp m0 m1 m2 f0 f1 f2 f3+H1 a b l p q r Kp m0 m1 m2 f0 f1 f2 f3*w+H2 a b l p q r Kp m0 m1 m2 f0 f1 f2 f3*w^2) := by
  have h2 : t^2+1=0 := by simp [h2]
  rw [hx,hd]
  unfold formH H0 H1 H2
  have nd : 4*a^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ na)
  apply mul_left_cancel₀ nd
  rw [mul_div_cancel₀ _ nd,splitSource nd]
  linear_combination (40*a^3*b*l/3 - 24*a^3*p - 32*a^3*t^2 + 72*a^3 + 16*a^2*b*r/3 - 208*a^2*l*w^2/9 + 8*a^2*q*w + 40*a*r*w^2/3)*h2

end LastAF
end QSR.Integration.Ord.AxisField.Lower
