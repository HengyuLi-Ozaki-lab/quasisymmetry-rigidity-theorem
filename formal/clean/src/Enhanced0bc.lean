import Laws0bc
import RowThree0bc
import RowSweep0bc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Slow0bc
open Taylor0av
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
variable {F : Type} [_root_.Field F]

structure Enhanced (L w x t : ℕ→F) : Prop extends Laws L w x t where
  H3 : series (chart L w x t) rowThree=0
  sweep : series (chart L w x t) rowSweep=0

end QSR.Integration.Ord.AxisField.Lower.Slow0bc
