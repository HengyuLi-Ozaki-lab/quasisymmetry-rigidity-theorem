import PinFastTerms
noncomputable section
namespace QSR.PinCert
set_option maxHeartbeats 22000000
set_option maxRecDepth 35000

theorem contractA (c M t : ℝ) (v : Free) :
    (M) * num0 c M t v +
      (-2) * num1 c M t v =
    (10*c^2) * ev c M t rawA := by
  simp only [rc,rp,rs,rm,num0,num1,rawA,ev,xe,he,Int.cast_ofNat,Int.cast_neg,Int.cast_zero,mul_zero,add_zero,zero_add]
  ring

end QSR.PinCert
