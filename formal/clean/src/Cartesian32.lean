import Assembly31

/-! Cartesian identities in the measured complex frame.
The companion factor x − i y is algebraic and needs no conjugation on F. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

private theorem companion_rate :
    f.s = f.N * f.m + f.z * (d f.x - ii F * d f.y) := by
  have ci : d (ii F) = 0 := d.map_algebraMap _
  unfold s
  rw [f.factor,Derivation.leibniz,smul_eq_mul,smul_eq_mul,f.dz]
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ci]
  ring

private theorem rate_components : d f.x + ii F * d f.y = f.m * f.z := by
  have ci : d (ii F) = 0 := d.map_algebraMap _
  rw [← f.dz,z,Derivation.map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    ci,mul_zero,add_zero]

theorem cartesian_speed :
    d f.x * d f.x + d f.y * d f.y = f.s * f.m - f.N * (f.m * f.m) := by
  rw [f.companion_rate]
  calc
    _ = (d f.x + ii F*d f.y)*(d f.x - ii F*d f.y) := by
      linear_combination (d f.y)^2 * ii_square F
    _ = _ := by rw [f.rate_components]; ring

theorem cartesian_area :
    2 * (ii F * (f.x * d f.y - f.y * d f.x)) = 2 * (f.N * f.m) - f.s := by
  rw [f.companion_rate,f.factor]
  have e : f.z * (f.x - ii F * f.y) * f.m =
      (d f.x + ii F*d f.y) * (f.x - ii F*f.y) := by
    rw [f.rate_components]
    ring
  rw [e,z]
  ring

variable [CharZero F]

theorem dot_identity :
    2*(d f.x*d (d f.x) + d f.y*d (d f.y) + (f.N*f.m*f.ell + f.s*(f.m^2-f.ell)/2)) =
      f.m*d f.s := by
  have t := congrArg d f.cartesian_speed
  simp only [Derivation.map_add,map_sub,Derivation.leibniz,smul_eq_mul] at t
  unfold ell s at *
  linear_combination t

theorem area_identity :
    ii F*d (d (f.x*d f.y-f.y*d f.x)) =
      f.N*d f.ell + 2*f.s*f.ell + f.m*d f.s - d (d f.s)/2 := by
  have ci : d (ii F) = 0 := d.map_algebraMap _
  have d2 : d 2 = 0 := by simpa only [map_ofNat] using d.map_algebraMap (2:ℂ)
  have twice (J : F) (h : 2 * (ii F * J) = 2 * (f.N * f.m) - f.s) :
      ii F*d (d J) = f.N*d f.ell + 2*f.s*f.ell + f.m*d f.s - d (d f.s)/2 := by
    have t := congrArg d (congrArg d h)
    simp only [Derivation.map_add,map_sub,Derivation.leibniz,smul_eq_mul,ci,d2,
      mul_zero,add_zero] at t
    unfold ell s at *
    linear_combination t / 2
  exact twice _ f.cartesian_area

end QSR.Integration.Ord.AxisField.Fiber
