import VerifyHf
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open PackT Taylor0av First0aw Labels0au
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E] [CharZero E] {σ : ℕ → E}

theorem restore (f : Fact σ) (e6 : ev σ rem6=0) (e7 : ev σ rem7=0)
    (e8 : ev σ rem8=0) (e9 : ev σ rem9=0) (e10 : ev σ rem10=0) :
    let a := σ 2
    let w := σ 0
    let b := -2*w^2/a
    jRows (a*b^3) (b^2*σ 1) (σ 5) (b*σ 13) (b*σ 4) (b*σ 3) (b^3*σ 14) (b^3*σ 15/w) := by
  have p9 : ev σ fix9Hf = 0 := by
    change ev σ rem9 - (σ 1 / 2) * ev σ rem7 = 0
    rw [e9,e7,mul_zero,sub_zero]
  have p10 : ev σ fix10Hf = 0 := by
    change ev σ rem10 - (σ 1 * ev σ rem8 - (ev σ sol3Hf / 4) * ev σ rem7) = 0
    rw [e10,e8,e7,mul_zero,mul_zero,sub_zero,sub_zero]
  exact ⟨fromHf f e6 verify6Hf, fromHf f e7 verify7Hf, fromHf f e8 verify8Hf,
    fromHf f p9 verify9Hf, fromHf f p10 verify10Hf⟩

end QSR.Integration.Ord.AxisField.Lower.Series0ax
