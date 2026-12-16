import Values2p
import Cells12V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_7_2p : compute2o equations2o plan2o_7 = vP2p7 := by
  have q : runCode (equations2o 7) = CellsV.snap13393 := CellsV.valueY1V
  unfold plan2o_7
  simp only [pair2p,unit2p,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
