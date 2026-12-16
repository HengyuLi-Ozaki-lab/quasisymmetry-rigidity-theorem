import CheckAHa
import CheckBHa
namespace QSR.Integration.Ord.AxisField.Lower.Labels0au
variable {E : Type} [_root_.Field E] [CharZero E]

theorem noA (H L V G : E) (m : aM L ≠ 0) (v : aRows H L V G) : False :=
  CheckHa.aimpossible H L V G m v

theorem noB (H L V G : E) (m : bM L ≠ 0) (v : bRows H L V G) : False :=
  CheckHa.bimpossible H L V G m v

end QSR.Integration.Ord.AxisField.Lower.Labels0au
