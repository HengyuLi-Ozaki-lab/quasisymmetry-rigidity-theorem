import ValuesW
import Cells8V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 48000000
set_option maxRecDepth 200000

theorem blockW1 : compute equationsT1 planT1_1 = mW1 := by
  have q : runCode (equationsT1 1) = CellsV.snap13215 := CellsV.valueR3V
  unfold planT1_1
  simp only [pairW,unitW,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
