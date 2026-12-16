import PinFastTerms
noncomputable section
namespace QSR.PinCert
set_option maxHeartbeats 22000000
set_option maxRecDepth 35000

theorem contractB (c M t : ℝ) (v : Free) :
    (-6) * num2 c M t v +
      (1) * num3 c M t v +
      (8*M) * num4 c M t v +
      (M) * num5 c M t v =
    (16*c^2) * ev c M t rawB := by
  simp only [rc,rp,rs,rm,num2,num3,num4,num5,rawB,ev,xe,he,Int.cast_ofNat,Int.cast_neg,Int.cast_zero,mul_zero,add_zero,zero_add]
  ring

end QSR.PinCert
