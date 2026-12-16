import ValuesW
import Cells12V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 48000000
set_option maxRecDepth 200000

theorem blockW7 : compute equationsT1 planT1_7 = mW7 := by
  have q : runCode (equationsT1 7) = CellsV.snap13393 := CellsV.valueY1V
  unfold planT1_7
  simp only [pairW,unitW,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
