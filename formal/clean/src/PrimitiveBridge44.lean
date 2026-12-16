import Assembly43

/-! Reduction of the undifferentiated M-source to the primitive test.
The change of the dot multiplier contributes even when the angular
coefficient of the derivative is the only one retained. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 230000
variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

theorem primitive_coefficient (u v a : F) :
    8*f.E2 u v a = 4*f.D1 u v + f.N*(16*u*f.x+20*a*j) := by
  have c : f.N/f.z = f.x-ii F*f.y :=
    (div_eq_iff f.z_ne).mpr (f.factor.trans (mul_comm _ _))
  rw [E2,D1,c,z]
  ring

theorem primitive_dot_rate (a : F) (ha : a ≠ 0) (da : d a = 0) (hk : k ≠ 0)
    (ex : f.x = 4*k/a*d k+(-4*k^2*j)) :
    d (a^2/(16*k^6)) = -6*(a^2/(16*k^6))*(a*j+2*(a/(8*k^2))*f.x) := by
  have d16 : d 16 = 0 := by simpa only [map_ofNat] using d.map_algebraMap (16:ℂ)
  rw [ex,deriv_div d _ _ (mul_ne_zero (by norm_num) (pow_ne_zero 6 hk))]
  simp only [Derivation.leibniz,Derivation.leibniz_pow,nsmul_eq_mul,Nat.cast_ofNat,
    smul_eq_mul,d16,da,mul_zero,zero_mul,zero_add,add_zero,show 6-1=5 from rfl]
  field_simp (config := {maxDischargeDepth := 30})
  ring

theorem primitive_source_eq (a u v B M Y Y₀ Q E : F)
    (dc : d B = -6*B*(a*j+2*u*f.x)) (cn : 8*B ≠ 0)
    (yr : d Y + Y₀ = 0) (qr : Q = d M + E) :
    d (M-j*Y-B*((d f.x)^2+(d f.y)^2)) + E - j*Y₀ -
      6*B*(d f.x*d (d f.x)+d f.y*d (d f.y)) -
      B*f.N*(4*u*f.x+14*a*j)*f.m^2 =
      8*B*(Q/(8*B)+f.polarT-f.E2 u v a*f.m^2) -
      (d j*Y + d B*(f.s*f.m) + 4*B*((d f.s-f.D1 u v*f.m)*f.m)) := by
  have speed : (d f.x)^2+(d f.y)^2 = f.s*f.m-f.N*f.m^2 := by
    simp only [pow_two,f.cartesian_speed]
  have rate : d ((d f.x)^2+(d f.y)^2) =
      2*(d f.x*d (d f.x)+d f.y*d (d f.y)) := by
    rw [pow_two,pow_two,Derivation.map_add]
    simp only [Derivation.leibniz,smul_eq_mul]
    ring
  rw [map_sub,map_sub,Derivation.leibniz,Derivation.leibniz d B,
    rate,speed,qr,mul_sub (8*B),mul_add (8*B),mul_div_cancel₀ _ cn,polarT,dc]
  simp only [smul_eq_mul]
  linear_combination -j*yr - 4*B*f.dot_identity + B*f.m^2*f.primitive_coefficient u v a

theorem primitive_read (a u v B M Y Y₀ Q E : F)
    (hb : B ∈ layer d k j 0) (dc : d B = -6*B*(a*j+2*u*f.x)) (cn : 8*B ≠ 0)
    (yr : d Y + Y₀ = 0) (qr : Q = d M + E)
    (cy : f.Cut 1 Y) (rd : f.Cut 0 (d f.s-f.D1 u v*f.m)) :
    f.Cut 1 (d (M-j*Y-B*((d f.x)^2+(d f.y)^2)) + E - j*Y₀ -
      6*B*(d f.x*d (d f.x)+d f.y*d (d f.y)) -
      B*f.N*(4*u*f.x+14*a*j)*f.m^2) ↔
    f.Cut 1 (Q/(8*B)+f.polarT-f.E2 u v a*f.m^2) := by
  rw [f.primitive_source_eq a u v B M Y Y₀ Q E dc cn yr qr]
  have b := layers_mono d k j (show 0 ≤ 1 by decide) hb
  have dj : d j ∈ layer d k j 1 := (pair_mem d k j (le_refl 1)).2
  have four : (4:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 4
  have eight : (8:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 8
  have small := ((Cut.left dj cy).add
    (Cut.left (deriv_layer d k j hb) (Cut.slope W.turn))).add
    (Cut.left (mul_mem four b) (rd.mul W.turn))
  constructor
  · intro h
    simpa only [sub_add_cancel,mul_div_cancel_left₀ _ cn] using (h.add small).div (mul_mem eight b)
  · intro h
    exact (Cut.left (mul_mem eight b) h).sub small

end QSR.Integration.Ord.AxisField.Fiber
