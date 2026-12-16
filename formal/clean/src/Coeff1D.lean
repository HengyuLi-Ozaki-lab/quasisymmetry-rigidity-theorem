import Core1D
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

noncomputable def pR {E : Type} [_root_.Field E] (a c l D F w t f : E) :=
  c*(c*t^2+6*w*f*t+(4*F*(w^2+c)-c*l)*t+4*f^2-3*l*f*w-2*F*l*(w^2+c)+a*l)-a*D

noncomputable def pJ {E : Type} [_root_.Field E] (c l D F N w t f : E) :=
  c*((2*c-w^2)*t^2-8*w*f*t+3*F*(w^2+c)*t+(-4*c*l+2*D)*t)+(12*c*l-7*D)*f*w-F*(-c*l+2*D)*w^2+c*N

noncomputable def dJ {E : Type} [_root_.Field E] (c l D F w t f : E) :=
  -3*D*F*c*w-3*D*F*w^3+9*D*c*f+3*F*c^2*f+10*F*c^2*l*w-14*F*c^2*t*w+3*F*c*f*w^2+10*F*c*l*w^3-14*F*c*t*w^3-16*c^2*f*l+12*c^2*f*t+2*c^2*t^2*w-8*c*f^2*w-2*c*f*t*w^2+2*c*t^2*w^3

noncomputable def coefL {E : Type} [_root_.Field E] (a c l D F U : E) :=
  2*(-9*D+5*F*c-12*U+a+15*c*l)

noncomputable def coefM {E : Type} [_root_.Field E] (c l F U : E) :=
  -(5*F*c-4*U+c*l)/2

noncomputable def coefR {E : Type} [_root_.Field E] (a c l D F N U : E) :=
  (-12*D*F*c+8*D*U-2*D*a-3*F^2*c^2-6*F*U*c+22*F*c^2*l+4*N*c+12*U^2-4*U*a-18*U*c*l+4*a*c*l)/2

noncomputable def coefS {E : Type} [_root_.Field E] (c l D F N U : E) :=
  c*(2*D*U+3*F*U*c+N*c+2*U^2-4*U*c*l)


variable {E : Type} [_root_.Field E] {a c l D F N w t f : E}

theorem radicalIdentity (a l D F w t f : E) (nc : c≠0) :
    c*rad a c l D F w t f=pR a c l D F w t f := by
  unfold pR rad
  linear_combination -(div_mul_cancel₀ (a*D) nc)

theorem momentIdentity (l D F N w t f : E) (nc : c≠0) :
    c*adj c l D F N w t f=pJ c l D F N w t f := by
  unfold pJ adj
  linear_combination div_mul_cancel₀ ((12*c*l-7*D)*f*w) nc -
    div_mul_cancel₀ (F*(-c*l+2*D)*w^2) nc

theorem obstruction [CharZero E] (a c l D F N w t f v U : E)
    (hv : v=w*(f+F*w/2)) (hu : U=c*t+v)
    (eq : w*dJ c l D F w t f+(2*w^2+c)*pJ c l D F N w t f+
      w^2*(c*a*(l-2*t)+pR a c l D F w t f)=0) :
    (18*w^2-6*c)*v^2+(-2*F*(w^2)^2+coefL a c l D F U*w^2)*v+
    (F*coefM c l F U*(w^2)^2+coefR a c l D F N U*w^2+coefS c l D F N U)=0 := by
  rw [hu,hv]
  unfold coefL coefM coefR coefS
  unfold dJ pJ pR at eq
  linear_combination eq

end QSR.Integration.Ord.AxisField.Lower.Bounded1
