import PinFastTerms
noncomputable section
namespace QSR.PinCert
set_option maxHeartbeats 22000000
set_option maxRecDepth 35000

theorem contractE (c M t : ℝ) (v : Free) :
    (M) * num8 c M t v +
      (-3*M) * num9 c M t v +
      (2*M) * num10 c M t v +
      (2*M) * num11 c M t v +
      (1080*M^2*t^2 + 3024*M^2 + 3720*M*c^2 + 5760*M*c*t - 4320*c^2*t^2 + 1248*c^2) * num2 c M t v +
      (-180*M^2*t^2 - 504*M^2 - 540*M*c^2 - 960*M*c*t + 720*c^2*t^2 - 208*c^2) * num3 c M t v +
      (-240*M^3*t^2 - 2240*M^3 - 3440*M^2*c^2 - 5760*M^2*c*t + 3520*M*c^2*t^2 - 2432*M*c^2) * num4 c M t v +
      (336*M*c^2) * num6 c M t v =
    (64*c^2) * ev c M t rawE := by
  simp only [rc,rp,rs,rm,num8,num9,num10,num11,num2,num3,num4,num6,rawE,ev,xe,he,Int.cast_ofNat,Int.cast_neg,Int.cast_zero,mul_zero,add_zero,zero_add]
  ring

end QSR.PinCert
