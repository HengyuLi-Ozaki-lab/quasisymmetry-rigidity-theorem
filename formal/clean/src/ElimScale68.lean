import Terms68

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 27000000
set_option maxRecDepth 9000

/-! Exact scaling by the weights of the field coordinates and their derivatives. -/

theorem elim_scale_A68 {F : Type} [Field F] {c w u x y dx dy ddy : F}
    (nw : w ≠ 0) (eq : A68 c w u x y dx dy ddy = 0) :
    A68 (c*(w⁻¹)^2) 1 (u*(w⁻¹)^2) (x*w⁻¹) (y*w⁻¹)
      (dx*(w⁻¹)^2) (dy*(w⁻¹)^2) (ddy*(w⁻¹)^3) = 0 := by
  have scale (s : F) :
      A68 (c*s^2) (w*s) (u*s^2) (x*s) (y*s) (dx*s^2) (dy*s^2) (ddy*s^3) =
        A68 c w u x y dx dy ddy * s^2 := by
    unfold A68
    ring
  specialize scale w⁻¹
  rw [mul_inv_cancel₀ nw,eq,zero_mul] at scale
  exact scale

theorem elim_scale_R68 {F : Type} [Field F] {c w u x y dx dy ddy : F}
    (nw : w ≠ 0) (eq : R68 c w u x y dx dy ddy = 0) :
    R68 (c*(w⁻¹)^2) 1 (u*(w⁻¹)^2) (x*w⁻¹) (y*w⁻¹)
      (dx*(w⁻¹)^2) (dy*(w⁻¹)^2) (ddy*(w⁻¹)^3) = 0 := by
  have scale (s : F) :
      R68 (c*s^2) (w*s) (u*s^2) (x*s) (y*s) (dx*s^2) (dy*s^2) (ddy*s^3) =
        R68 c w u x y dx dy ddy * s^2 := by
    unfold R68
    ring
  specialize scale w⁻¹
  rw [mul_inv_cancel₀ nw,eq,zero_mul] at scale
  exact scale

theorem elim_scale_DA68 {F : Type} [Field F] {c w u x y dx dy ddy : F}
    (nw : w ≠ 0) (eq : DA68 c w u x y dx dy ddy = 0) :
    DA68 (c*(w⁻¹)^2) 1 (u*(w⁻¹)^2) (x*w⁻¹) (y*w⁻¹)
      (dx*(w⁻¹)^2) (dy*(w⁻¹)^2) (ddy*(w⁻¹)^3) = 0 := by
  have scale (s : F) :
      DA68 (c*s^2) (w*s) (u*s^2) (x*s) (y*s) (dx*s^2) (dy*s^2) (ddy*s^3) =
        DA68 c w u x y dx dy ddy * s^3 := by
    unfold DA68
    ring
  specialize scale w⁻¹
  rw [mul_inv_cancel₀ nw,eq,zero_mul] at scale
  exact scale

theorem elim_scale_DDA68 {F : Type} [Field F] {c w u x y dx dy ddy : F}
    (nw : w ≠ 0) (eq : DDA68 c w u x y dx dy ddy = 0) :
    DDA68 (c*(w⁻¹)^2) 1 (u*(w⁻¹)^2) (x*w⁻¹) (y*w⁻¹)
      (dx*(w⁻¹)^2) (dy*(w⁻¹)^2) (ddy*(w⁻¹)^3) = 0 := by
  have scale (s : F) :
      DDA68 (c*s^2) (w*s) (u*s^2) (x*s) (y*s) (dx*s^2) (dy*s^2) (ddy*s^3) =
        DDA68 c w u x y dx dy ddy * s^4 := by
    unfold DDA68
    ring
  specialize scale w⁻¹
  rw [mul_inv_cancel₀ nw,eq,zero_mul] at scale
  exact scale

theorem elim_scale_DR68 {F : Type} [Field F] {c w u x y dx dy ddy : F}
    (nw : w ≠ 0) (eq : DR68 c w u x y dx dy ddy = 0) :
    DR68 (c*(w⁻¹)^2) 1 (u*(w⁻¹)^2) (x*w⁻¹) (y*w⁻¹)
      (dx*(w⁻¹)^2) (dy*(w⁻¹)^2) (ddy*(w⁻¹)^3) = 0 := by
  have scale (s : F) :
      DR68 (c*s^2) (w*s) (u*s^2) (x*s) (y*s) (dx*s^2) (dy*s^2) (ddy*s^3) =
        DR68 c w u x y dx dy ddy * s^3 := by
    unfold DR68
    ring
  specialize scale w⁻¹
  rw [mul_inv_cancel₀ nw,eq,zero_mul] at scale
  exact scale

theorem elim_scale_G68 {F : Type} [Field F] {c w u x y dx dy ddy : F}
    (nw : w ≠ 0) (eq : G68 c w u x y dx dy ddy = 0) :
    G68 (c*(w⁻¹)^2) 1 (u*(w⁻¹)^2) (x*w⁻¹) (y*w⁻¹)
      (dx*(w⁻¹)^2) (dy*(w⁻¹)^2) (ddy*(w⁻¹)^3) = 0 := by
  have scale (s : F) :
      G68 (c*s^2) (w*s) (u*s^2) (x*s) (y*s) (dx*s^2) (dy*s^2) (ddy*s^3) =
        G68 c w u x y dx dy ddy * s^6 := by
    unfold G68
    ring
  specialize scale w⁻¹
  rw [mul_inv_cancel₀ nw,eq,zero_mul] at scale
  exact scale

end QSR.Integration.Ord.AxisField.Lower
