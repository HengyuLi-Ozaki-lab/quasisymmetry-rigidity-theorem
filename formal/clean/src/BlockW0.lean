import ValuesW
import Cells68V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 48000000
set_option maxRecDepth 200000

theorem blockW0 : compute equationsT1 planT1_0 = mW0 := by
  have q : runCode (equationsT1 0) = CellsV.snap12912 := CellsV.valueF2V
  unfold planT1_0
  simp only [pairW,unitW,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
