import Assembly32

/-! Eliminate dY using its row. Differentiating the two leading quadratic
terms supplies the missing coefficient and cancels the mixed term. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] [CharZero F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

theorem split_dot (ds : f.W 1 (d f.s)) (dl : f.W 3 (d f.ell)) {Y Y0 M E B : F}
    (hb : B ∈ layer d k j 0) (wy : f.W 2 Y) (row : d Y + Y0 = 0)
    (first : f.W 1 (M-j*Y-B*((d f.x)^2+(d f.y)^2+f.s*d f.y/2)))
    (last : f.W 2 (E-j*Y0-B*(6*(d f.x*d (d f.x)+d f.y*d (d f.y))-f.s*d (d f.y)/2))) :
    f.W 2 (d M + E - 8*B*(d f.x*d (d f.x)+d f.y*d (d f.y))) := by
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have dx := f.first_weight _ f.xy_mem.1
  have dy := f.first_weight _ f.xy_mem.2
  have speed : f.W 2 ((d f.x)^2+(d f.y)^2+f.s*d f.y/2) := by
    rw [pow_two,pow_two]
    exact ((dx.mul dx).add (dy.mul dy)).add ((W.rad.mul dy).div two)
  have dj : d j ∈ layer d k j 1 := (pair_mem d k j (le_refl 1)).2
  have db := deriv_layer d k j hb
  have b := layers_mono d k j (show 0 ≤ 1 by decide) hb
  have all := ((((first.rate ds dl).add last).add (W.left dj wy)).add
    (W.left db speed)).add (W.left b ((ds.mul dy).div two))
  have const : d (2:F)⁻¹ = 0 := by
    simpa only [map_ofNat,map_inv₀] using d.map_algebraMap ((2:ℂ)⁻¹)
  refine (show d M + E - 8*B*(d f.x*d (d f.x)+d f.y*d (d f.y)) = _ from ?_).symm ▸ all
  simp only [map_add,map_sub,pow_two,div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,const]
  linear_combination j * row

end QSR.Integration.Ord.AxisField.Fiber
