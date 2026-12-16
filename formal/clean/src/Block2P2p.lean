import Values2p
import Rows1U
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_2_2p : compute2o equations2o plan2o_2 = vP2p2 := by
  have q : runCode (equations2o 2) = dU2 := rootR2U
  unfold plan2o_2
  simp only [pair2p,unit2p,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
