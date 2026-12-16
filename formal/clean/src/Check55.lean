import Run55
import LeftNodes55
import RightCode55

/-! The kernel checks the entire identity by exact reduction. -/
namespace QSR.Integration.Ord.AxisField.Lower
open Pack
set_option maxHeartbeats 1600000000
set_option maxRecDepth 120000

theorem polynomial_check55 :
    zeroCheck (runCode (.sub left55 right55)) = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Lower
