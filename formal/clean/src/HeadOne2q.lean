import Center2q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

noncomputable def headOne2q {F : Type} [CommRing F] (a l r5 s u t w X Y B : F) : F :=
    (((24576*s^3*t^2)*u^9 +
    ((-73728*a*l*s*t^4 + 24576*a*r5*s*t^4 + 491520*s^3*t^2 - 61440*s^2*t^4*w)*u^8 +
    (-6144*B*s^2*t^4 + 1327104*a*l*s*t^4 - 442368*a*r5*s*t^4 - 6782976*s^3*t^2 - 9216*s^2*t^5 + 798720*s^2*t^4*w)*u^7)) +
    ((-122880*B*s^2*t^4 + 73728*X*s^2*t^4 + 884736*Y*s^2*t^4 - 5013504*a*l*s*t^4 + 1671168*a*r5*s*t^4 + 21823488*s^3*t^2 + 196608*s^2*t^5 - 4300800*s^2*t^4*w)*u^6 +
    ((811008*B*s^2*t^4 - 49152*X*s^2*t^4 - 4128768*Y*s^2*t^4 + 5308416*a*l*s*t^4 - 1769472*a*r5*s*t^4 - 21233664*s^3*t^2 - 552960*s^2*t^5 + 12533760*s^2*t^4*w)*u^5 +
    (-1327104*B*s^2*t^4 - 884736*X*s^2*t^4 + 5308416*Y*s^2*t^4 - 13271040*s^2*t^4*w)*u^4)))

noncomputable def line2q {F : Type} [CommRing F] (a l r5 s u t w X Y B : F) : F :=
    (((384*s^3*t^2)*u^6 +
    ((-1152*a*l*s*t^4 + 384*a*r5*s*t^4 + 7680*s^3*t^2 - 960*s^2*t^4*w)*u^5 +
    (-96*B*s^2*t^4 + 20736*a*l*s*t^4 - 6912*a*r5*s*t^4 - 105984*s^3*t^2 - 144*s^2*t^5 + 12480*s^2*t^4*w)*u^4)) +
    ((-1920*B*s^2*t^4 + 1152*X*s^2*t^4 + 13824*Y*s^2*t^4 - 78336*a*l*s*t^4 + 26112*a*r5*s*t^4 + 340992*s^3*t^2 + 3072*s^2*t^5 - 67200*s^2*t^4*w)*u^3 +
    ((12672*B*s^2*t^4 - 768*X*s^2*t^4 - 64512*Y*s^2*t^4 + 82944*a*l*s*t^4 - 27648*a*r5*s*t^4 - 331776*s^3*t^2 - 8640*s^2*t^5 + 195840*s^2*t^4*w)*u^2 +
    (-20736*B*s^2*t^4 - 13824*X*s^2*t^4 + 82944*Y*s^2*t^4 - 207360*s^2*t^4*w)*u^1)))

theorem headOne_spec2q {F : Type} [Field F] [CharZero F] (a l r5 s u t w X Y B : F) :
    headOne2q a l r5 s u t w X Y B = (4*u)^3*line2q a l r5 s u t w X Y B := by
  unfold headOne2q line2q
  ring

theorem line_spec2q {F : Type} [Field F] [CharZero F] (a l r5 s u t w X Y B : F)
    (ns : s≠0) (nt : t≠0) :
    line2q a l r5 s u t w X Y B =
    s^2*t^3*(-8*u*t*(5*(u-2)*obs2k (u-2) t w (s/t^2) (a*(3*l-r5)/s) X Y B 1 +
      rOne2k (u-2) t w (s/t^2) (a*(3*l-r5)/s) X Y B 1)) := by
  unfold line2q obs2k rOne2k
  simp only [div_eq_mul_inv]
  linear_combination (s*t^4*(1152*a*l*u^5 - 20736*a*l*u^4 + 78336*a*l*u^3 - 82944*a*l*u^2 - 384*a*r5*u^5 + 6912*a*r5*u^4 - 26112*a*r5*u^3 + 27648*a*r5*u^2)) * (mul_inv_cancel₀ ns) +
    (s^3*t^3*(t⁻¹)*(-384*u^6 - 7680*u^5 + 105984*u^4 - 340992*u^3 + 331776*u^2) + s^3*t^2*(-384*u^6 - 7680*u^5 + 105984*u^4 - 340992*u^3 + 331776*u^2)) * (mul_inv_cancel₀ nt)

end QSR.Integration.Ord.AxisField.Lower
