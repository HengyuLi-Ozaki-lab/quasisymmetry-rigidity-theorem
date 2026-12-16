import TermH1F
import TermR1F
import TermJ1F
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

section
variable {E : Type} [_root_.Field E] [CharZero E]
variable (a b l T : E)
noncomputable def h0 := polyrhsH a b l T 0/(2*b)
noncomputable def h1 (a T : E) := -8*(a+T^3)
noncomputable def r0 := polyrhsR a b l T 0/(4*(a*b))
noncomputable def r1 := polyrhsR a b l T 1/(4*(a*b))-r0 a b l T
noncomputable def j0 := polyrhsJ a b l T 0/(48*(a*b)^2)
noncomputable def j1 := polyrhsJ a b l T 1/(48*(a*b)^2)-j0 a b l T+33*T^2
noncomputable def j2 (T : E) := -33*T^2

theorem hEval (w : E) (hb : b≠0) :
    polyrhsH a b l T w/(2*b)=h0 a b l T+h1 a T*w^2 := by
  apply (div_eq_iff (mul_ne_zero (by norm_num : (2:E)≠0) hb)).mpr
  unfold h0 h1
  rw [add_mul,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hb)]
  unfold polyrhsH
  ring

theorem rEval (w : E) (hab : a*b≠0) :
    polyrhsR a b l T w/(4*(a*b))=r0 a b l T+r1 a b l T*w^2 := by
  have n : 4*(a*b)≠0 := mul_ne_zero (by norm_num) hab
  apply (div_eq_iff n).mpr
  unfold r1 r0
  rw [add_mul,div_mul_cancel₀ _ n,mul_right_comm (_-_) (w^2),sub_mul,
    div_mul_cancel₀ _ n,div_mul_cancel₀ _ n]
  unfold polyrhsR
  ring

theorem jEval (w : E) (hab : a*b≠0) :
    polyrhsJ a b l T w/(48*(a*b)^2)=j0 a b l T+j1 a b l T*w^2+j2 T*(w^2)^2 := by
  have n : 48*(a*b)^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hab)
  apply (div_eq_iff n).mpr
  unfold j1 j0 j2
  rw [add_mul,add_mul (_/_) (_*_),div_mul_cancel₀ _ n,
    mul_right_comm (_+_) (w^2),add_mul (_-_),sub_mul,div_mul_cancel₀ _ n,div_mul_cancel₀ _ n]
  unfold polyrhsJ
  ring

theorem spectrum (hab : a*b≠0) :
    r1 a b l 0=6*a*l ∧ j1 a b l 0=7*a*l ∧ r0 a b 0 0= -a^2 := by
  have n : 4*(a*b)≠0 := mul_ne_zero (by norm_num) hab
  have j : 48*(a*b)^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hab)
  refine ⟨?_,?_,?_⟩
  · unfold r1 r0
    rw [←sub_div]
    apply (div_eq_iff n).mpr
    unfold polyrhsR
    ring
  · unfold j1 j0
    rw [←sub_div,zero_pow (by decide : 2≠0),mul_zero,add_zero]
    apply (div_eq_iff j).mpr
    unfold polyrhsJ
    ring
  · unfold r0
    apply (div_eq_iff n).mpr
    unfold polyrhsR
    ring

end

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
