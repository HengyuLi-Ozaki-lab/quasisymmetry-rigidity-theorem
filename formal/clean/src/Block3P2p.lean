import Values2p
import Rows0U
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_3_2p : compute2o equations2o plan2o_3 = vP2p3 := by
  have q : runCode (equations2o 3) = dU1 := rootR1U
  unfold plan2o_3
  simp only [pair2p,unit2p,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
