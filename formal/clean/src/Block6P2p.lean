import Values2p
import Cells3V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_6_2p : compute2o equations2o plan2o_6 = vP2p6 := by
  have q : runCode (equations2o 6) = CellsV.snap13276 := CellsV.valueY0V
  unfold plan2o_6
  simp only [pair2p,unit2p,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
