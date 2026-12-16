import PinFastTerms
noncomputable section
namespace QSR.PinCert
set_option maxHeartbeats 22000000
set_option maxRecDepth 35000

theorem contractC (c M t : ℝ) (v : Free) :
    (M) * num7 c M t v +
      (-30*t^2) * num2 c M t v +
      (5*t^2) * num3 c M t v +
      (30*M*t^2) * num4 c M t v =
    (8) * ev c M t rawC := by
  simp only [rc,rp,rs,rm,num7,num2,num3,num4,rawC,ev,xe,he,Int.cast_ofNat,Int.cast_neg,Int.cast_zero,mul_zero,add_zero,zero_add]
  ring

end QSR.PinCert
