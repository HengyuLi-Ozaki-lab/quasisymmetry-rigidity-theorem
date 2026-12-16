import Sub6X0au
import Sub7X0au
import Sub8X0au
import Sub9X0au
import Sub10X0au
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Labels0au
open PackT
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]

theorem projectA [CharZero E] {M U X T H L V G : E}
    (p : jRows M U X T H L V G) (m : M=aM L) (u : U=aU M H L)
    (x : X=aX L) (t : T=aT L) : aRows H L V G := by
  subst U M X T
  obtain ⟨q6,q7,q8,q9,q10⟩ := p
  exact ⟨applya6 _ _ _ _ q6,applya7 _ _ _ _ q7,applya8 _ _ _ _ q8,
    applya9 _ _ _ _ q9,applya10 _ _ _ _ q10⟩

theorem projectB [CharZero E] {M U X T H L V G : E}
    (p : jRows M U X T H L V G) (m : M=bM L) (u : U=bU M H L)
    (x : X=bX L) (t : T=bT L) : bRows H L V G := by
  subst U M X T
  obtain ⟨q6,q7,q8,q9,q10⟩ := p
  exact ⟨applyb6 _ _ _ _ q6,applyb7 _ _ _ _ q7,applyb8 _ _ _ _ q8,
    applyb9 _ _ _ _ q9,applyb10 _ _ _ _ q10⟩

end QSR.Integration.Ord.AxisField.Lower.Labels0au
