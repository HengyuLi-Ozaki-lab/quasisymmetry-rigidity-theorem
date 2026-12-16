import Chunks2iK
import Sparse2iK
noncomputable section
namespace QSR.Integration.RankI
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2200000000
set_option maxRecDepth 300000
namespace Compact
theorem checked : certify g0 g1 g2 g3 u0 u1 u2 u3 den = true := by
  decide +kernel
end Compact

end QSR.Integration.RankI

