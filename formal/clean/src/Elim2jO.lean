import Data2jO

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
theorem elim2jO {F : Type} [Field F] [CharZero F] {p t w A J X Y B E : F}
    (np : p+2≠0) (nt : t≠0)
    (k : 14*p^3+241*p^2+224*p-72≠0) (u : 14*p^2+71*p+80≠0)
    (r0 : obs2j p t w A J X Y B E=0) (r1 : rOne2jO p t w A J X Y B E=0)
    (r2 : rTwo2jO p t w A J X Y B E=0) (r3 : rThree2jO p t w A J X Y B E=0) :
    X=0 ∧ Y=0 ∧ B=0 ∧ E=0 := by
  unfold obs2j at r0
  unfold rOne2jO at r1
  unfold rTwo2jO at r2
  unfold rThree2jO at r3
  have eq3 : (72*t*(p + 2)^4*(14*p^3 + 241*p^2 + 224*p - 72))*E=0 := by
    linear_combination (-4340*p^5 - 30454*p^4 - 75876*p^3 - 84184*p^2 - 41432*p - 7056)*r0 +
        (-2632*p^4 - 17428*p^3 - 38582*p^2 - 34240*p - 10408)*r1 +
        (-378*p^3 - 2251*p^2 - 3940*p - 2044)*r2 +
        (-14*p^2 - 71*p - 80)*r3
  have ez := (mul_eq_zero.mp eq3).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nt) (pow_ne_zero _ np)) k)
  subst E
  have eq0 : (-384*(p + 2)^4*(14*p^2 + 71*p + 80))*X=0 := by
    linear_combination (-310*p^5 - 5680*p^4 - 20856*p^3 - 27368*p^2 - 15824*p - 4224)*r0 +
        (-90*p^4 - 1638*p^3 - 3972*p^2 - 208*p + 2368)*r1 +
        (-5*p^3 - 88*p^2 - 104*p + 224)*r2
  have eq1 : (-768*(p + 2)^5*(14*p^2 + 71*p + 80))*Y=0 := by
    linear_combination (-62*p^6 + 1188*p^5 + 12248*p^4 + 36120*p^3 + 43296*p^2 + 23392*p + 5504)*r0 +
        (-18*p^5 + 462*p^4 + 3720*p^3 + 7240*p^2 + 1824*p - 2368)*r1 +
        (-p^4 + 30*p^3 + 192*p^2 + 192*p - 224)*r2
  have eq2 : (-96*(p + 2)^5*(14*p^2 + 71*p + 80))*B=0 := by
    linear_combination (-62*p^6 + 940*p^5 + 9592*p^4 + 28456*p^3 + 36032*p^2 + 21440*p + 5440)*r0 +
        (-18*p^5 + 390*p^4 + 3056*p^3 + 6312*p^2 + 3280*p - 480)*r1 +
        (-p^4 + 26*p^3 + 160*p^2 + 192*p - 80)*r2
  exact ⟨(mul_eq_zero.mp eq0).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ np)) u),
    (mul_eq_zero.mp eq1).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ np)) u),
    (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ np)) u),rfl⟩

end QSR.Integration.Ord.AxisField.Lower
