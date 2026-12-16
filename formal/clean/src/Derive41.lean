import Stable41

/-! The coefficient of D(Q/c+T) comes from the derivative of E₂. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1750000

omit [CharZero F] in
theorem polar_cut : f.Cut 2 f.polarT := by
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have m2 : f.W 2 (f.m^2) := by rw [pow_two]; exact W.turn.mul W.turn
  rw [polarT,mul_comm (f.N*f.m)]
  exact (Cut.angle (W.left f.Nz_mem.1 W.turn)).add
    ((Cut.slope (m2.sub W.jerk)).div two)

omit [CharZero F] in
theorem primitive_cut {Q c : F} (hc : c ∈ layer d k j 1)
    (t : f.W 2 (Q+c*f.polarT)) : f.Cut 2 Q := by
  simpa only [add_sub_cancel_right] using (Cut.low t).sub (Cut.left hc f.polar_cut)

theorem derive_cut (ds : f.W 1 (d f.s)) (hr : f.W 2 (d f.ell+2*f.s*f.ell/f.N))
    {Q c u v a : F} (hc : c ∈ layer d k j 0) (cn : c ≠ 0)
    (hu : u ∈ layer d k j 0) (hv : v ∈ layer d k j 0) (ha : a ∈ layer d k j 0)
    (t : f.W 2 (Q+c*f.polarT))
    (e : f.Cut 1 (Q/c+f.polarT-f.E2 u v a*f.m^2))
    (p : f.Cut 2 (d Q/c-f.P3 u*f.m^3)) :
    f.Cut 2 (d f.polarT - (f.dE2 u v - f.P3 u)*f.m^3) := by
  have cm := layers_mono d k j (show 0 ≤ 1 by decide) hc
  obtain ⟨me,de⟩ := f.e2_terms hu hv ha
  have m2 : f.W 2 (f.m^2) := by rw [pow_two]; exact W.turn.mul W.turn
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have corr := ((f.primitive_cut cm t).right (deriv_layer d k j hc)).div (pow_mem cm 2)
  have tail : f.Cut 2 (f.ell*(2*f.E2 u v a*f.m)) :=
    .angle (W.left (mul_mem two me) W.turn)
  have deriv := e.rate ds hr
  rw [map_sub,Derivation.map_add,deriv_div d Q c cn,Derivation.leibniz,
    Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,show d f.m = f.ell from rfl] at deriv
  convert (((deriv.sub p).add corr).add (de.mul m2)).add tail using 1
  rw [sub_div,show d Q*c/c^2 = d Q/c from by rw [pow_two,mul_div_mul_right _ _ cn]]
  ring

theorem lift_balance (ds : f.W 1 (d f.s)) (hr : f.W 2 (d f.ell+2*f.s*f.ell/f.N))
    {u v : F} (a : f.Cut 0 (d f.s - f.D1 u v*f.m))
    (b : f.Cut 1 (d f.ell+2*f.s*f.ell/f.N - f.R2 u v*f.m^2))
    (e : f.Cut 2 (d f.polarT - (f.dE2 u v - f.P3 u)*f.m^3)) :
    f.VerticalCubic f.balance (f.verticalC u) := by
  have m2 : f.W 2 (f.m^2) := by rw [pow_two]; exact W.turn.mul W.turn
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have j0 := Cut.left (pow_mem f.Nz_mem.1 3)
    ((((e.sub (Cut.left f.Nz_mem.1 (b.mul W.turn))).sub ((a.mul m2).div two)).add
      ((Cut.slope hr).div two)).add ((Cut.angle ds).div two))
  have aux : f.Cut 2 (f.balance-f.verticalC u*f.m^3) := by
    rw [← f.final_coefficient u v]
    convert j0 using 1
    rw [f.d_polarT,balance]
    simp only [div_eq_mul_inv]
    have hh : f.N*f.N⁻¹ = 1 := mul_inv_cancel₀ f.N_ne
    linear_combination -(f.N^2*f.ell*(f.N^2*f.ell+f.s^2))*hh
  exact aux.unpack

end QSR.Integration.Ord.AxisField.Fiber
