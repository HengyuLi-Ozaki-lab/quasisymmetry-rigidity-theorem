import ValuesW
import Cells15V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 48000000
set_option maxRecDepth 200000

theorem blockW9 : compute equationsT1 planT1_9 = mW9 := by
  have q : runCode (equationsT1 9) = CellsV.snap13635 := CellsV.valueX0V
  unfold planT1_9
  simp only [pairW,unitW,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
