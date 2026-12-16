import Assembly43

/-! Differentiated radial equation and oriented area in the vertical quotient. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

private theorem cut_equiv {a b x y : F} (ha : a ∈ layer d k j 1) (na : a ≠ 0)
    (hb : b ∈ layer d k j 1) (nb : b ≠ 0)
    (res : f.Cut 1 (a*x-b*y)) : f.Cut 1 x ↔ f.Cut 1 y := by
  constructor
  · intro hx
    have z := ((Cut.left ha hx).sub res).div hb
    rwa [sub_sub_cancel,mul_div_cancel_left₀ _ nb] at z
  · intro hy
    have z := (res.add (Cut.left hb hy)).div ha
    rwa [sub_add_cancel,mul_div_cancel_left₀ _ na] at z

private theorem radial_twice {u v : F} (hu : u ∈ layer d k j 0) (hv : v ∈ layer d k j 0)
    (ds : f.W 1 (d f.s)) (hr : f.W 2 (d f.ell+2*f.s*f.ell/f.N))
    (rd : f.Cut 0 (d f.s-f.D1 u v*f.m)) :
    f.Cut 1 (d (d f.s) - 2*(4*f.N*u-v)*f.x*f.m^2) := by
  have four : f.Still 4 := f.stable (by simpa using (layer d k j 0).natCast_mem 4)
  have eight : f.Still 8 := f.stable (by simpa using (layer d k j 0).natCast_mem 8)
  have A := ((four.mul f.fixed_N).mul (f.stable hu)).sub (f.stable hv)
  have C := ((eight.mul (f.stable (ii_mem _))).mul f.fixed_N).mul (f.stable hu)
  have dr := f.linear_rate A A.neg C
  have e : (4*f.N*u-v)*f.z + -(4*f.N*u-v)*(f.N/f.z) + 8*ii F*f.N*u =
      f.D1 u v := by unfold D1; ring
  have ex : (4*f.N*u-v)*f.z - -(4*f.N*u-v)*(f.N/f.z) =
      2*(4*f.N*u-v)*f.x := by rw [← f.reflected,z]; ring
  rw [e,ex] at dr
  have mem : f.D1 u v ∈ layer d k j 1 := by
    rw [← e]
    exact add_mem (add_mem (mul_mem A.1 f.Nz_mem.2)
      (mul_mem A.neg.1 (div_mem f.Nz_mem.1 f.Nz_mem.2))) C.1
  have tail : f.Cut 1 (f.ell*f.D1 u v) := .angle (.base mem)
  have res := ((rd.rate ds hr).add (dr.mul W.turn)).add tail
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,show d f.m = f.ell from rfl] at res
  convert res using 1
  ring

variable [CharZero F]

private theorem first_area_cut (ds : f.W 1 (d f.s)) :
    f.Cut 1 (d (f.x*d f.y-f.y*d f.x)) := by
  have ci : d (ii F) = 0 := d.map_algebraMap _
  have d2 : d 2 = 0 := by simpa only [map_ofNat] using d.map_algebraMap (2:ℂ)
  have eq := congrArg d f.cartesian_area
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,ci,d2,mul_zero,add_zero,
    show d f.m = f.ell from rfl,show d f.N = f.s from rfl] at eq
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have nii : ii F ≠ 0 := (map_ne_zero (algebraMap ℂ F)).mpr Complex.I_ne_zero
  have a : f.Cut 1 (f.N*f.ell) := by rw [mul_comm]; exact .angle (.base f.Nz_mem.1)
  have b : f.Cut 1 (f.m*f.s) := by rw [mul_comm]; exact .slope W.turn
  rw [← mul_assoc 2 (ii F)] at eq
  have h := ((Cut.left two (a.add b)).sub (.low ds)).div (mul_mem two (ii_mem _))
  rw [←eq,mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero nii)] at h
  simp only [map_sub,Derivation.leibniz,smul_eq_mul]
  exact h

private theorem angle_equiv {u v : F} (hu : u ∈ layer d k j 0) (hv : v ∈ layer d k j 0)
    (ds : f.W 1 (d f.s)) (hr : f.W 2 (d f.ell+2*f.s*f.ell/f.N))
    (rd : f.Cut 0 (d f.s-f.D1 u v*f.m)) :
    f.Cut 1 (d (d (f.x*d f.y-f.y*d f.x)) - ((4*f.N*u-v)*f.y-8*f.N*u)*f.m^2) ↔
    f.Cut 1 (d f.ell+2*f.s*f.ell/f.N - f.R2 u v*f.m^2) := by
  have nii : ii F ≠ 0 := (map_ne_zero (algebraMap ℂ F)).mpr Complex.I_ne_zero
  apply f.cut_equiv (ii_mem _) nii f.Nz_mem.1 f.N_ne
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have res := (rd.mul W.turn).sub ((f.radial_twice hu hv ds hr rd).div two)
  have sum : f.N*f.R2 u v + f.D1 u v = (4*f.N*u-v)*f.z - 8*ii F*f.N*u := by
    simp only [D1,R2,div_eq_mul_inv]
    ring
  convert res using 1
  rw [mul_sub (ii F),f.area_identity,mul_sub f.N, mul_add f.N, mul_div_cancel₀ _ f.N_ne]
  unfold z at sum
  linear_combination f.m^2 * sum

theorem area_source_iff {u v G Y Y0 : F}
    (hu : u ∈ layer d k j 0) (hv : v ∈ layer d k j 0)
    (hg : G ∈ layer d k j 0) (gn : G ≠ 0) (row : d Y + Y0 = 0)
    (ds : f.W 1 (d f.s)) (hr : f.W 2 (d f.ell+2*f.s*f.ell/f.N))
    (rd : f.Cut 0 (d f.s-f.D1 u v*f.m)) :
    let A := f.x*d f.y-f.y*d f.x
    f.Cut 1 (d (Y-G*d A) + Y0 - G*d (d A) -
      (-2*G*((4*f.N*u-v)*f.y-8*f.N*u))*f.m^2) ↔
    f.Cut 1 (d f.ell+2*f.s*f.ell/f.N - f.R2 u v*f.m^2) := by
  intro A
  rw [←f.angle_equiv hu hv ds hr rd]
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  apply f.cut_equiv (one_mem (layer d k j 1)) one_ne_zero
    (mul_mem (neg_mem two) (layers_mono d k j (show 0 ≤ 1 by decide) hg))
    (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) gn)
  have res := ((f.first_area_cut ds).right (deriv_layer d k j hg)).neg
  convert res using 1
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  unfold A
  linear_combination row

end QSR.Integration.Ord.AxisField.Fiber
