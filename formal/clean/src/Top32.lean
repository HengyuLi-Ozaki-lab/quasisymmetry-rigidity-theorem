import Assembly31

/-! The derivative of the polar primitive implies the drop in the fourth weight. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] [CharZero F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

noncomputable def polarT : F := f.N*f.m*f.ell + f.s*(f.m^2-f.ell)/2

theorem d_polarT :
    d f.polarT = f.ell*(f.N^2*f.ell+f.s^2)/f.N +
      (f.N*f.m-f.s/2)*(d f.ell+2*f.s*f.ell/f.N) + d f.s*(f.m^2-f.ell)/2 := by
  have eq : f.polarT + f.polarT =
      f.N*f.m*f.ell + f.N*f.m*f.ell + f.s*(f.m^2-f.ell) := by
    unfold polarT
    ring
  have de := congrArg d eq
  simp only [map_add,map_sub,pow_two,Derivation.leibniz,smul_eq_mul,
    show d f.N = f.s from rfl,show d f.m = f.ell from rfl] at de
  field_simp [f.N_ne]
  linear_combination 2 * f.N^2 * de

theorem drop_of_primitive (ds : f.W 1 (d f.s)) (ang : f.W 2 (d f.ell + 2*f.s*f.ell/f.N))
    (dt : f.W 3 (d f.polarT)) : f.TopDrop := by
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have ms : f.W 1 (f.N*f.m-f.s/2) := (W.left f.Nz_mem.1 W.turn).sub (W.rad.div two)
  have sq : f.W 2 (f.m^2 - f.ell) := by
    rw [pow_two]
    exact (W.turn.mul W.turn).sub W.jerk
  rw [f.d_polarT] at dt
  have top := ((dt.sub ((ds.mul sq).div two)).sub (ms.mul ang)).right f.Nz_mem.1
  rwa [add_sub_cancel_right,add_sub_cancel_right,div_mul_cancel₀ _ f.N_ne] at top

end QSR.Integration.Ord.AxisField.Fiber
