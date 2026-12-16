import ValuesW
import Cells37V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 48000000
set_option maxRecDepth 200000

theorem blockW8 : compute equationsT1 planT1_8 = mW8 := by
  have q : runCode (equationsT1 8) = CellsV.snap13582 := CellsV.valueY2V
  unfold planT1_8
  simp only [pairW,unitW,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
