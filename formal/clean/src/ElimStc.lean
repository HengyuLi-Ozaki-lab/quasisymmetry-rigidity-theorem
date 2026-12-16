import LowStc

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Delay
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 880000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y
open Strong0aa StationaryStrong

theorem necessary {E : Type} [Field E] [CharZero E]
    {a b l K p r m0 m1 m2 f0 f1 f2 f3 w t xi c s : E}
    (na : a≠0) (nw : w≠0)
    (sq : 2*w^2+a*b=0) (pp : 12*p-(5*xi-22)-6*b*l=0)
    (rr : 6*b*r-a*(2*xi-22+3*b*l)=0)
    (odd : a*(f1-3*m1)-b*f3=0)
    (eq : coreW (coef0 a b l K p 0 r m0 m1 m2 f0 f1 f2 f3) (coef1 a b l K p 0 r m0 m1 m2 f0 f1 f2 f3) (coef2 a b l K p 0 r m0 m1 m2 f0 f1 f2 f3) (coef3 a b l K p 0 r m0 m1 m2 f0 f1 f2 f3) (coef4 a b l K p 0 r m0 m1 m2 f0 f1 f2 f3) (coef5 a b l K p 0 r m0 m1 m2 f0 f1 f2 f3) w t*(-(a*b)-w^2)
      -lower a b l p 0 r w t (-4*c) c (2*c) s (-s) 0=0) :
    9*K*a*b + 9*a*b*l + 18*a*b*t*(xi - 10) + 4*a*xi^2 - 10*a*xi - 608*a - 72*b*f2 + 288*b*m2=0 := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (32:E)≠0) (pow_ne_zero 2 na)) nw)
  unfold coreW coef1 coef2 coef4 coef5 at eq
  unfold lower at eq
  linear_combination 3*eq-1728*a^2*b*odd+(-288*K*a^2*w - 144*a^2*b*l^2*w + 576*a^2*b*l*t*w - 1728*a^2*f1 + 1152*a^2*l*p*w + 288*a^2*l*w + 5184*a^2*m1 - 2304*a^2*p*t*w + 1152*a^2*t*w + 1728*a*b*f3 - 576*a*b*l*r*w + 1152*a*b*r*t*w + 2304*a*f2*w - 9216*a*m2*w - 2304*a*p*r*w - 4608*a*r*w + 1728*b*r^2*w)*sq+(96*a^3*b*l*w - 192*a^3*b*t*w + 384*a^3*w - 192*a^2*b*r*w)*pp+(-144*a^2*b*l*w + 192*a^2*b*t*w - 64*a^2*w*xi - 1504*a^2*w + 288*a*b*r*w)*rr

end QSR.Integration.Ord.AxisField.Lower.Delay
