import Assembly118

/-! Eliminate μ in the finite chart. The final expression is the fifth
polynomial of CREST divided by e²g. This is a field calculation only. -/
namespace QSR.Integration.Ord.AxisField.Lower

set_option maxHeartbeats 4200000

theorem finite123 {F : Type*} [Field F] [CharZero F] (t μ : F)
    (cub : 11+32*t+μ*t*(1+2*t)=0)
    (quart : 6+μ*(45+268*t+316*t^2)+μ^2*(7*t+24*t^2+20*t^3)=0) :
    16*t^2+263*t+88=0 ∧ μ=(377-16*t)/632 ∧
      170+416*t+μ*(277+2556*t+6220*t^2+4672*t^3)+
        μ^2*(63*t+316*t^2+532*t^3+304*t^4) ≠ 0 := by
  -- The eliminant uses no division by t or by 1+2t.
  have r : 16*t^2+263*t+88=0 := by
    linear_combination (t*quart-(10*μ*t^2+7*μ*t-2*t-32)*cub)/4
  refine ⟨r,?_,?_⟩
  · rw [eq_div_iff (by norm_num : (632:F) ≠ 0)]
    linear_combination ((-4080*t-65657)*cub+(510*μ*t+79*μ+8160)*r)/11
  intro fifth
  have nt : t ≠ 0 := by
    intro ht
    rw [ht] at r
    norm_num at r
  have line : 1120*t+383=0 := by
    apply mul_left_cancel₀ nt
    linear_combination ((152*μ*t^3+190*μ*t^2+63*μ*t-96*t^2-718*t-416)*cub+
      (192*t+52)*r-t*fifth)/24
  have bad : (5141:F)=0 := by
    linear_combination (1120*t+18027)*line-78400*r
  norm_num at bad

end QSR.Integration.Ord.AxisField.Lower
