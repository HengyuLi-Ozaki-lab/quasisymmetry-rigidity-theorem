import ReadStb

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StrongRead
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
open Strong0aa

theorem value {E : Type} [Field E] [CharZero E]
    {a b l K p r m0 m1 m2 f0 f1 f2 f3 w t C T1 xi : E}
    (na : a≠0)
    (sq : 2*w^2+a*b=0) (pp : 12*p-(5*xi-22)-6*b*l=0)
    (rr : 6*b*r-a*(2*xi-22+3*b*l)=0)
    (odd : a*(f1-3*m1)-b*f3=0)
    (eq : readH a b l K p 0 r m0 m1 m2 f0 f1 f2 f3 w t (-4*C) C (2*C) (8*C)
      T1 (-T1) 0=0) :
    36*a*b*t=63*K*a*b+27*a*b*l+216*a*f0-576*a*m0-144*b*f2+432*b*m2-a*(xi^2+92*xi+280) := by
  apply mul_left_cancel₀ (mul_ne_zero (show (8:E)≠0 by norm_num) (pow_ne_zero 2 na))
  unfold readH at eq
  linear_combination -3*eq-1728*a*w*odd + (-72*K*a^2 - 144*a^2*b*l^2 + 720*a^2*l*p - 216*a^2*l - 864*a^2*t - 288*a*b*l*r + 576*a*f2 - 2304*a*m2 - 864*a*p*r - 288*a*r + 576*b*r^2)*sq + (-84*a^3*b*l - 456*a^3 + 72*a^2*b*r)*pp + (216*a^2*b*l - 4*a^2*xi + 728*a^2 - 192*a*b*r)*rr

end QSR.Integration.Ord.AxisField.Lower.StrongRead
