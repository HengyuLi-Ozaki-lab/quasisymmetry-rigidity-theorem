import Assembly39

/-! Separate the angular rate of the fourth-power coefficient. The two
remaining multipliers lie in the first layer and need not be constant. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1400000
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

noncomputable def verticalC (U : F) := U*f.N^4*(f.z-f.N/f.z+16*ii F)

private theorem vertical_factor_mem :
    f.z-f.N/f.z+16*ii F ∈ layer d k j 1 := by
  have h16 : (16:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 16
  exact add_mem (sub_mem f.Nz_mem.2 (div_mem f.Nz_mem.1 f.Nz_mem.2))
    (mul_mem h16 (ii_mem _))

theorem verticalC_mem {U : F} (hu : U ∈ layer d k j 0) :
    f.verticalC U ∈ layer d k j 1 :=
  mul_mem (mul_mem (layers_mono d k j (show 0 ≤ 1 by decide) hu) (pow_mem f.Nz_mem.1 4))
    f.vertical_factor_mem


theorem verticalC_rate {U : F} (hu : U ∈ layer d k j 0) :
    ∃ a b : F, a ∈ layer d k j 1 ∧ b ∈ layer d k j 1 ∧
      d (f.verticalC U) - U*f.N^4*(f.N/f.z+f.z)*f.m = a+f.s*b := by
  have u := layers_mono d k j (show 0 ≤ 1 by decide) hu
  have h4 : (4:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 4
  have du := deriv_layer d k j hu
  have c := f.vertical_factor_mem
  have n := f.Nz_mem.1
  have z := f.Nz_mem.2
  refine ⟨d U*f.N^4*(f.z-f.N/f.z+16*ii F),
    4*U*f.N^3*(f.z-f.N/f.z+16*ii F)-U*f.N^4/f.z,
    mul_mem (mul_mem du (pow_mem n 4)) c,
    sub_mem (mul_mem (mul_mem (mul_mem h4 u) (pow_mem n 3)) c)
      (div_mem (mul_mem u (pow_mem n 4)) z),?_⟩
  have di : d (ii F) = 0 := d.map_algebraMap _
  have d16 : d 16 = 0 := by simpa only [map_ofNat] using d.map_algebraMap (16:ℂ)
  simp only [verticalC,Derivation.map_add,map_sub,Derivation.leibniz,smul_eq_mul,
    Derivation.leibniz_pow,nsmul_eq_mul,Nat.cast_ofNat,show 4-1=3 from rfl,
    deriv_div d f.N f.z f.z_ne,f.dz,di,d16,s]
  field_simp (config := { maxDischargeDepth := 30 }) [f.z_ne]
  ring

end QSR.Integration.Ord.AxisField.Fiber
