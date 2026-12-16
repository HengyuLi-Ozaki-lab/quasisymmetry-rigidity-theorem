import ValuesW
import Rows1U
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 48000000
set_option maxRecDepth 200000

theorem blockW2 : compute equationsT1 planT1_2 = mW2 := by
  have q : runCode (equationsT1 2) = dU2 := rootR2U
  unfold planT1_2
  simp only [pairW,unitW,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT
