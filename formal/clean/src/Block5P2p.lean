import Values2p
import Cells48V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_5_2p : compute2o equations2o plan2o_5 = vP2p5 := by
  have q : runCode (equations2o 5) = CellsV.snap13721 := CellsV.valueX1V
  unfold plan2o_5
  simp only [pair2p,unit2p,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
