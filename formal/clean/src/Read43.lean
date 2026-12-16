import Assembly42

/-! From the radial primitive and its independently computed derivative
to the coefficient of Ds. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1850000
variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

theorem d1_identity (a : F) (ha : a ≠ 0) (hk : k ≠ 0) :
    a/(4*k^4)*f.D1 (a/(8*k^2)) (k^4/a) =
      ii F*f.N*a^2/(4*k^6)-(1/2-f.N*a^2/(4*k^6))*ii F*f.y := by
  have c : f.N/f.z = f.x-ii F*f.y :=
    (div_eq_iff f.z_ne).mpr (f.factor.trans (mul_comm _ _))
  rw [D1,c,z]
  field_simp (config := {maxDischargeDepth := 35})
  ring

theorem radial_read {a L : F} (ma : a ∈ layer d k j 0) (ha : a ≠ 0) (hk : k ≠ 0)
    (ds : f.W 1 (d f.s)) (hr : f.W 2 (d f.ell+2*f.s*f.ell/f.N))
    (base : L-(a/(4*k^4)*f.s + f.x*(1/2-f.N*a^2/(4*k^6))-f.N*j*a^2/k^4)
      ∈ layer d k j 0)
    (rate : f.Cut 0 (d L-ii F*f.N*a^2/(4*k^6)*f.m)) :
    f.Cut 0 (d f.s-f.D1 (a/(8*k^2)) (k^4/a)*f.m) := by
  have lo := layers_mono d k j (show 0 ≤ 1 by decide)
  obtain ⟨mk,mj⟩ : k ∈ layer d k j 0 ∧ j ∈ layer d k j 0 := pair_mem d k j (le_refl 0)
  have four : (4:F) ∈ layer d k j 0 := by simpa using (layer d k j 0).natCast_mem 4
  have two : (2:F) ∈ layer d k j 0 := by simpa using (layer d k j 0).natCast_mem 2
  have A := div_mem ma (mul_mem four (pow_mem mk 4))
  have B := (f.stable (div_mem (one_mem _) two)).sub (f.fixed_N.mul
    (f.stable (div_mem (pow_mem ma 2) (mul_mem four (pow_mem mk 6)))))
  have C := f.fixed_N.mul (f.stable (div_mem (mul_mem mj (pow_mem ma 2)) (pow_mem mk 4)))
  have dx := (f.cartesian_cut ds hr).1
  have h := (f.stable base).2
  rw [show f.N*a^2/(4*k^6) = f.N*(a^2/(4*k^6)) by ring,
      show f.N*j*a^2/k^4 = f.N*(j*a^2/k^4) by ring] at h
  simp only [map_sub,Derivation.map_add] at h
  rw [Derivation.leibniz,Derivation.leibniz] at h
  simp only [smul_eq_mul] at h
  have target := ((((rate.sub h).sub (Cut.slope (W.base (deriv_layer d k j A)))).sub
    (Cut.left f.xy_mem.1 B.2)).sub (Cut.left B.1 dx)).add C.2
  have n : a/(4*k^4) ≠ 0 := div_ne_zero ha (mul_ne_zero (by norm_num) (pow_ne_zero 4 hk))
  suffices res : f.Cut 0 (a/(4*k^4)*(d f.s-f.D1 (a/(8*k^2)) (k^4/a)*f.m)) by
    simpa only [mul_div_cancel_left₀ _ n] using res.div (lo A)
  rw [mul_sub,← mul_assoc,f.d1_identity a ha hk]
  convert target using 1
  ring

end QSR.Integration.Ord.AxisField.Fiber
