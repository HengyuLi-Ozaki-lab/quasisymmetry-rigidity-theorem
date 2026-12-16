import Scale76
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

theorem no_pole76 {F : Type} [Field F] [CharZero F] (c y : F)
    (nc : c ≠ 0) (ny : y+2 ≠ 0)
    (e : mix76 c 1 2 8 c (2*c) 1 y (y*(y+2)) = 0) : False := by
  apply mul_ne_zero (mul_ne_zero (by norm_num : (4:F) ≠ 0) nc) (pow_ne_zero 2 ny)
  unfold mix76 at e
  linear_combination e

theorem no_integral76 {F : Type} [Field F] [CharZero F] (a c b w z : F)
    (na : a ≠ 0) (nc : c ≠ 0) (nb : b ≠ 0) (rel : c^2 = -4*a^2)
    (p : mix76 c 1 2 8 c (2*c) z 0 0 + ps76 a w b 1 2 8 c (2*c) = 0)
    (q : hh76 a 1 2 8 48 z 0 0 0 + hs76 a w b 1 2 8 c (2*c) (8*c) (48*c) = 0) : False := by
  have u : 16*c*z+8*b*a^2-64*a^2*w=0 := by
    unfold mix76 ps76 at p
    linear_combination p-22*w*rel
  have v : 576*a^2*z+24*c*b*a^2+576*c*a^2*w=0 := by
    unfold hh76 hs76 at q
    linear_combination q-26*c*w*rel
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (96:F) ≠ 0) nc) nb) (pow_ne_zero 2 na)
  linear_combination 9*c*u+v-144*z*rel

end QSR.Integration.Ord.AxisField.Lower
