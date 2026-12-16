import ValuesW
import Cells3V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 48000000
set_option maxRecDepth 200000

theorem blockW6 : compute equationsT1 planT1_6 = mW6 := by
  have q : runCode (equationsT1 6) = CellsV.snap13276 := CellsV.valueY0V
  unfold planT1_6
  simp only [pairW,unitW,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
