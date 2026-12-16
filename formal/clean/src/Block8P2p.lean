import Values2p
import Cells37V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_8_2p : compute2o equations2o plan2o_8 = vP2p8 := by
  have q : runCode (equations2o 8) = CellsV.snap13582 := CellsV.valueY2V
  unfold plan2o_8
  simp only [pair2p,unit2p,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
