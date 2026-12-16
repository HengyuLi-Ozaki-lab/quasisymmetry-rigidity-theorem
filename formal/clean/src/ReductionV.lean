import ReuseU
import Rows1U
import Cells8V

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 45000000
set_option maxRecDepth 200000

open CellsV

noncomputable def cacheV (i : ℕ) : Data :=
  if i=1 then snap13215 else if i=2 then dU2 else if i=3 then dU1 else if i=4 then dU0
  else if i=6 then snap13276 else runCode (equationsT1 i)

theorem cacheV_correct (i : ℕ) : runCode (equationsT1 i) = cacheV i := by
  by_cases hi : i < 7
  · interval_cases i
    · rfl
    · exact valueR3V
    · exact rootR2U
    · exact rootR1U
    · exact rootR0U
    · rfl
    · exact valueY0V
  · unfold cacheV
    split_ifs <;> first | rfl | omega

theorem reductionV :
    inspectPlan equationsT1 totalT1 rhsT1 = inspectCachedU cacheV totalT1 rhsT1 :=
  transferU cacheV_correct _ _

end QSR.Integration.Ord.AxisField.Lower.PackT
