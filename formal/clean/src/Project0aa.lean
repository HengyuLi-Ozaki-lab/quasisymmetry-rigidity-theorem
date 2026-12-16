import Read0aa
import Transfer0z

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Strong0aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y

open Static0z

theorem project {E : Type} [Field E] [CharZero E]
    {a b l K p r m0 m1 m2 f0 f1 f2 f3 w t C T1 xi : E}
    (na : a≠0) (nw : w≠0)
    (sq : 2*w^2+a*b=0) (pp : 12*p-(5*xi-22)-6*b*l=0)
    (rr : 6*b*r-a*(2*xi-22+3*b*l)=0)
    (eq : read4 a b l K p 0 r m0 m1 m2 f0 f1 f2 f3 w t (-4*C) C (2*C) (8*C) (40*C)
      T1 (-T1) 0=0) :
    a*(40*(6*even a b m0 m2 f0 f2+3*a*b*K)-24*multi a b l K m0 m2+a*(xi^2-128*xi-620))
      -336*w*odd a b m1 f1 f3=0 := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (24:E)≠0 by norm_num) na) (pow_ne_zero 2 nw))
  unfold read4 at eq
  unfold even odd multi
  linear_combination -eq + (864*K*a^3*b + 96*K*a^2*w^2 + 424*a^3*b^2*l^2 - 156*a^3*b^2*l*t + 32*a^3*b*l*p - 2384*a^3*b*l - 96*a^3*b*p*t + 936*a^3*b*t - 1536*a^3*m0 + 2112*a^3*p^2 + 128*a^3*p + 12*a^3*xi^2 - 1536*a^3*xi - 3312*a^3 - 1312*a^2*b^2*l*r + 408*a^2*b^2*r*t - 768*a^2*b*f2 + 336*a^2*b*l^2*w^2 - 120*a^2*b*l*t*w^2 + 1536*a^2*b*m2 - 3648*a^2*b*p*r + 992*a^2*b*r - 2304*a^2*f1*w - 1536*a^2*l*p*w^2 + 2016*a^2*l*w^2 + 6912*a^2*m1*w + 480*a^2*p*t*w^2 - 288*a^2*t*w^2 + 2400*a*b^2*r^2 + 2304*a*b*f3*w + 576*a*b*l*r*w^2 - 240*a*b*r*t*w^2 - 768*a*f2*w^2 + 3072*a*m2*w^2 + 1536*a*p*r*w^2 - 768*a*r*w^2 - 960*b*r^2*w^2)*sq + (-448*a^4*b^2*l/3 - 24*a^4*b^2*t - 304*a^4*b*p - 380*a^4*b*xi/3 + 984*a^4*b + 624*a^3*b^2*r)*pp + (808*a^3*b^2*l/3 + 60*a^3*b^2*t + 968*a^3*b*xi/3 - 1072*a^3*b - 592*a^2*b^2*r)*rr

end QSR.Integration.Ord.AxisField.Lower.Strong0aa
