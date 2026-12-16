import ValuesW
import Cells48V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 48000000
set_option maxRecDepth 200000

theorem blockW5 : compute equationsT1 planT1_5 = mW5 := by
  have q : runCode (equationsT1 5) = CellsV.snap13721 := CellsV.valueX1V
  unfold planT1_5
  simp only [pairW,unitW,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
