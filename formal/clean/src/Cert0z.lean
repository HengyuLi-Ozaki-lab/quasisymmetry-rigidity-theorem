import ReadH0z
import ReadJ0z

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Static0z
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 210000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y


variable {E : Type} [Field E] [CharZero E]

noncomputable def multi (a b l K m0 m2 : E) := a*(2*m0-b*(K-l))+2*b*m2
noncomputable def even (a b m0 m2 f0 f2 : E) := a*(f0-3*m0)-b*f2+3*b*m2
noncomputable def odd (a b m1 f1 f3 : E) := a*(f1-3*m1)-b*f3

theorem project1 {a b l K p r m0 m1 m2 f0 f1 f2 f3 w x t : E} (nw : w≠0)
    (sq : w^2= -(a*b)) (e : b*r=a*(p-1)) (x0 : 2*x=w)
    (hh : rawH a b l K p 0 r m0 m1 m2 f0 f1 f2 f3 w x 0 t 0 0 = 0)
    (jj : rawJ a b l K p 0 r m0 m1 m2 f0 f1 f2 f3 w x = 0) :
    a^2*(a*(6*b*K+6*p-18-b*l)+12*even a b m0 m2 f0 f2+2*multi a b l K m0 m2)-
      12*a*w*odd a b m1 f1 f3=0 ∧
    a*(a*(7-3*b*K)-6*even a b m0 m2 f0 f2)+6*w*odd a b m1 f1 f3=0 := by
  have hx : x=w/2 := by linear_combination x0/2
  rw [hx] at hh jj
  unfold rawH at hh
  unfold rawJ at jj
  unfold multi even odd
  constructor
  · linear_combination hh - (-K*a^2 - 2*a^2*b*l^2 + 10*a^2*l*p - 6*a^2*l + 8*a^2*t - 4*a*b*l*r + 8*a*f2 - 32*a*m2 - 12*a*p*r - 14*a*r + 8*b*r^2)*sq - (-6*a*(-2*a*b*l - 5*a + 2*b*r))*e
  · apply mul_left_cancel₀ (mul_ne_zero (show (48:E)≠0 by norm_num) (pow_ne_zero 2 nw))
    linear_combination jj - (3*(24*K*a^2*b + 3*a^2*b^2*l^2 - 6*a^2*b*l*p - 2*a^2*b*l + 24*a^2*f0 - 96*a^2*m0 + 48*a^2*p^2 + 104*a^2*p - 172*a^2 - 6*a*b^2*l*r - 24*a*b*f2 + 48*a*b*m2 - 84*a*b*p*r - 124*a*b*r - 72*a*f1*w + 216*a*m1*w + 48*b^2*r^2 + 72*b*f3*w))*sq - (18*a*b*(-a*b*l + 10*a*p + 38*a - 8*b*r))*e

theorem project2 {a b l K p r m0 m1 m2 f0 f1 f2 f3 w x t : E} (nw : w≠0)
    (sq : w^2= -(a*b)) (e : b*r=a*(p-2)) (x0 : x=w)
    (hh : rawH a b l K p 0 r m0 m1 m2 f0 f1 f2 f3 w x 0 t 0 0 = 0)
    (jj : rawJ a b l K p 0 r m0 m1 m2 f0 f1 f2 f3 w x = 0) :
    2*a^2*(a*(3*b*K+6*p-30-3*b*l)+6*even a b m0 m2 f0 f2+multi a b l K m0 m2)-
      12*a*w*odd a b m1 f1 f3=0 ∧
    a*(a*(26-3*b*K)-6*even a b m0 m2 f0 f2)+6*w*odd a b m1 f1 f3=0 := by
  have hx : x=w := x0
  rw [hx] at hh jj
  unfold rawH at hh
  unfold rawJ at jj
  unfold multi even odd
  constructor
  · linear_combination hh - (-K*a^2 - 2*a^2*b*l^2 + 10*a^2*l*p - 13*a^2*l + 8*a^2*t - 4*a*b*l*r + 8*a*f2 - 32*a*m2 - 12*a*p*r - 8*a*r + 8*b*r^2)*sq - (-12*a*(-a*b*l - 3*a + b*r))*e
  · apply mul_left_cancel₀ (mul_ne_zero (show (48:E)≠0 by norm_num) (pow_ne_zero 2 nw))
    linear_combination jj - (3*(24*K*a^2*b + 3*a^2*b^2*l^2 - 6*a^2*b*l*p + 4*a^2*b*l + 24*a^2*f0 - 96*a^2*m0 + 48*a^2*p^2 + 80*a^2*p - 472*a^2 - 6*a*b^2*l*r - 24*a*b*f2 + 48*a*b*m2 - 84*a*b*p*r - 112*a*b*r - 72*a*f1*w + 216*a*m1*w + 48*b^2*r^2 + 72*b*f3*w))*sq - (18*a*b*(-a*b*l + 10*a*p + 44*a - 8*b*r))*e

end QSR.Integration.Ord.AxisField.Lower.Static0z
