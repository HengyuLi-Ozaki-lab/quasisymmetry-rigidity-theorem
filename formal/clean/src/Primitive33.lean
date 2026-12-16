import Assembly32

/-! Extract the oriented area derivative from the two parts of a cubic row. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

theorem area_second :
    d (f.x*d f.y - f.y*d f.x) = f.x*d (d f.y) - f.y*d (d f.x) := by
  simp only [map_sub,Derivation.leibniz,smul_eq_mul]
  ring

theorem area_third : d (d (f.x*d f.y - f.y*d f.x)) =
    f.x*d (d (d f.y)) - f.y*d (d (d f.x)) + d f.x*d (d f.y) - d f.y*d (d f.x) := by
  rw [f.area_second]
  simp only [map_sub,Derivation.leibniz,smul_eq_mul]
  ring

variable [CharZero F]

theorem split_area (ds : f.W 1 (d f.s)) (dl : f.W 3 (d f.ell)) {Y Y0 G : F}
    (hg : G ∈ layer d k j 0) (gn : G ≠ 0) (row : d Y + Y0 = 0)
    (first : f.W 1 (Y - G*d (f.x*d f.y - f.y*d f.x)))
    (last : f.W 2 (Y0 - G*d (d (f.x*d f.y - f.y*d f.x)))) :
    f.W 2 (d (d (f.x*d f.y - f.y*d f.x))) := by
  let a := f.x*d f.y - f.y*d f.x
  have aw : f.W 1 a := (W.left f.xy_mem.1 (f.first_weight f.y f.xy_mem.2)).sub
    (W.left f.xy_mem.2 (f.first_weight f.x f.xy_mem.1))
  have h := ((first.rate ds dl).add last).add ((aw.rate ds dl).right (deriv_layer d k j hg))
  change f.W 2 (d (Y - G*d a) + (Y0 - G*d (d a)) + d a*d G) at h
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h
  have eq : d Y - (G*d (d a) + d a*d G) + (Y0 - G*d (d a)) + d a*d G =
      -(2*G)*d (d a) := by linear_combination row
  rw [eq] at h
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  exact (f.scale_lower (neg_mem (mul_mem two (layers_mono d k j (show 0 ≤ 1 by decide) hg)))
    (neg_ne_zero.mpr (mul_ne_zero two_ne_zero gn))).mp h

end QSR.Integration.Ord.AxisField.Fiber
