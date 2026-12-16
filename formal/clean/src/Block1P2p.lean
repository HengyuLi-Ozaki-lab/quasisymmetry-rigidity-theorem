import Values2p
import Cells8V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_1_2p : compute2o equations2o plan2o_1 = vP2p1 := by
  have q : runCode (equations2o 1) = CellsV.snap13215 := CellsV.valueR3V
  unfold plan2o_1
  simp only [pair2p,unit2p,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
