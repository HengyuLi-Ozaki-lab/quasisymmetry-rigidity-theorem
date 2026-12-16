import HeadSv
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SieveSv
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 550000000
set_option maxRecDepth 240000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}

noncomputable def rel {F : Type} [Field F] (a b l p q r k i v : F) : F :=
  -341*a^3*b*k^6*l + 1364*a^3*k^6*p + 5024*a^3*k^6 - 5782*a^3*k^4*l^2 - 285*a^2*b^2*k^10*l + 1140*a^2*b*k^10*p + 1140*a^2*b*k^10 - 582*a^2*b*k^8*l^2 - 682*a^2*b*k^6*r + 48*a^2*k^8*l*p + 48*a^2*k^8*l - 24*a^2*k^6*l^3 - 570*a*b^2*k^10*r - 60*a*b*k^8*l*r + 144*a*k^8*p*r + 144*a*k^8*r - 72*a*k^6*l^2*r - 72*b*k^8*r^2 + i*(34692*a^3*k^4*q + 341104*a^3*k^4*v + 3420*a^2*b*k^8*q - 4560*a^2*b*k^8*v + 144*a^2*k^6*l*q - 192*a^2*k^6*l*v + 432*a*k^6*q*r - 576*a*k^6*r*v)

theorem cannot {F : Type} [Field F] [CharZero F] {a b l p q r k i v : F}
    (na : a ≠ 0) (nk : k ≠ 0) (sq : i^2= -1)
    (va : -v=i*k^2*((74: F)/19+4)/16-3*q/4-i*l^2/8)
    (ax : 4*a*p-2*b*r-a*b*l=a*(74/19))
    (sp : k^2=57/185*(l^2-6*i*q))
    (hit : rel a b l p q r k i v=0) : False := by
  have bad : 332640*a^3*k^6/19=0 := by
    unfold rel at hit
    linear_combination hit
      - 16*a*i*k^4*(-21319*a^2+285*a*b*k^4+12*a*k^2*l+36*k^2*r)*va
      - 2*a*k^4*(75*k^2-19*l^2)*(-21319*a^2+285*a*b*k^4+12*a*k^2*l+36*k^2*r)/19*sq
      - k^6*(341*a^2+285*a*b*k^4+12*a*k^2*l+36*k^2*r)*ax
      - 16140*a^3*k^4/19*185*sp
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ na))
    (pow_ne_zero _ nk)) (by norm_num)) bad

end QSR.Integration.Ord.AxisField.Lower.SieveSv
