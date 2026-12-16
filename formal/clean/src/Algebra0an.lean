import Level0aj
import ReadA0an
import ReadB0an
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0an
set_option maxHeartbeats 180000000
set_option maxRecDepth 160000

variable {F : Type} [Field F] [CharZero F] {β : ℚ}

theorem no_high (hi : β≠2) (t : F)
    (A : 2*t^2-10*t+β+10=0)
    (B : 4*t^3+2*t^2*β-40*t^2-13*t*β+130*t-(β:F)^2+26*β-144=0) : False := by
  have ev : -2*(t-3)*(t-2)*(4*t^2-25*t+42)=0 := by
    linear_combination B-(4*t^2-23*t-β+36)*A
  simp only [mul_eq_zero,neg_eq_zero,show (2:F)≠0 by norm_num,false_or,sub_eq_zero] at ev
  rcases ev with (h|h)|h
  · rw [h] at A
    have : β=2 := by exact_mod_cast (show (β:F)=2 by linear_combination A)
    exact hi this
  · rw [h] at A
    have : β=2 := by exact_mod_cast (show (β:F)=2 by linear_combination A)
    exact hi this
  have ht : 5*t=22-2*β := by linear_combination 2*A-h
  have d : (8*(22-2*(β:F))-125)^2+25*47=0 := by
    rw [←ht]
    linear_combination 400*h
  have e : (8*(22-2*β)-125)^2+25*47=0 := by exact_mod_cast d
  nlinarith [sq_nonneg (8*(22-2*β)-125)]

open Double0aj (records)

theorem obstruct (a b l w p q r α T ι : F)
    (hi : β≠2) (na : a≠0) (ni : ι≠0)
    (ea : residualA (records a b l w p q r α β 1 T ι)=0)
    (eb : residualB (records a b l w p q r α β 1 T ι)=0) : False := by
  change (((4*1)*ι)*(((((-10)*α)-(9*(β:F)))+(2*((α+(β:F))^2)))+10))=0 at ea
  have lowA := (mul_eq_zero.mp ea).resolve_left (mul_ne_zero (by norm_num) ni)
  change (((16*1)*a)*((((((((130*α)-((β:F)^2))+((2*(β:F))*((α+(β:F))^2)))-((β:F)*((13*α)+(13*(β:F)))))+(156*(β:F)))+(4*((α+(β:F))^3)))-(40*((α+(β:F))^2)))-144))=0 at eb
  have lowB := (mul_eq_zero.mp eb).resolve_left (mul_ne_zero (by norm_num) na)
  exact no_high hi (α+β) (by linear_combination lowA) (by linear_combination lowB)

end QSR.Integration.Ord.AxisField.Lower.Finite0an
