import RuleHf
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open PackT Taylor0av First0aw Labels0au
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E] [CharZero E] {σ : ℕ → E}

noncomputable def fix9Hf : Term55 :=
  .sub rem9 (.mul (.div (.atom 1) (.lit 2)) rem7)

noncomputable def fix10Hf : Term55 :=
  .sub rem10 (.sub (.mul (.atom 1) rem8) (.mul (.div sol3Hf (.lit 4)) rem7))

theorem verify6Hf : checkHf rem6 j6c 16 1 0 = true := by decide +kernel

theorem verify7Hf : checkHf rem7 j7c 24 1 1 = true := by decide +kernel

theorem verify8Hf : checkHf rem8 j8c 1152 3 0 = true := by decide +kernel

theorem verify9Hf : checkHf fix9Hf j9c 3840 3 1 = true := by decide +kernel

theorem verify10Hf : checkHf fix10Hf j10c 552960 5 0 = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.Series0ax
