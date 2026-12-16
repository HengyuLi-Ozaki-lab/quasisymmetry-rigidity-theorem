import Tail6Y0ay
import Tail7Y0ay
import Tail8Y0ay
import Tail9Y0ay
import Tail10Y0ay
import Strong0ay
import FinalHf
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open PackT Taylor0av First0aw Labels0au
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]

theorem finish [CharZero E] {l v w t : ℕ→E} {ξ : E} (h : Initial l v w t ξ) :
    ∃ W h T y z, Solved l ξ W h T y z := by
  refine ⟨w 0, -2*v 2/3, t 0, t 2, t 3, strongInput h, ?_⟩
  have b : -2*(w 0)^2/l 2=l 3 := readLabel h 3 (by decide) (by decide)
  rw [← b]
  have f := fact h
  exact restore f (reduced6 f) (reduced7 f) (reduced8 f) (reduced9 f) (reduced10 f)

end QSR.Integration.Ord.AxisField.Lower.Series0ax
