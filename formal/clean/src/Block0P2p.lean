import Values2p
import Cells68V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_0_2p : compute2o equations2o plan2o_0 = vP2p0 := by
  have q : runCode (equations2o 0) = CellsV.snap12912 := CellsV.valueF2V
  unfold plan2o_0
  simp only [pair2p,unit2p,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
