import OrbitGt
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGw
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT HarmonicGt
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 150000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m}
variable {N κ β η T J : ℝ} {x s : K}

theorem sign_relation (t : HarmonicGt.Orbit h N κ β η T J x s) : κ*T<0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have na : realInclusion κ ≠ 0 := (map_ne_zero realInclusion).mpr t.nk
  have nc : realInclusion (m.a*m.b) ≠ 0 := (map_ne_zero realInclusion).mpr m.laws.elliptic.ne'
  have realx : conjugateK x=x := by
    have g := congrArg conjugateK t.vp
    simp only [map_mul,map_add,map_sub,map_ofNat,map_one,conjR0h,realP] at g
    rw [t.vp] at g
    exact (add_right_cancel (mul_left_cancel₀ (mul_ne_zero na (Input.an m)) g)).symm
  have reals : conjugateK s=s := by
    have g := congrArg conjugateK t.dx
    rw [conjugateK_delta,realx,t.dx,map_mul,conjR0h] at g
    exact (mul_left_cancel₀ ((map_ne_zero realInclusion).mpr t.nn) g).symm
  have rk : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  by_contra! nn
  have tp := t.tpos
  have nt : T≠0 := left_ne_zero_of_mul tp.ne'
  have nt1 : 0≤κ*(T-1) := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero nt)
    convert mul_nonneg nn tp.le using 1
    ring
  have n0 : 0 ≤ κ*T/(m.a*m.b) := div_nonneg nn m.laws.elliptic.le
  let u₁ := realInclusion (Real.sqrt (κ*T/(m.a*m.b)))*s/k h
  let u₂ := realInclusion (Real.sqrt (κ*(T-1)))*(x+2*realInclusion T)/k h
  have ru₁ : conjugateK u₁=u₁ := by simp only [u₁,map_mul,map_div₀,conjR0h,reals,rk]
  have ru₂ : conjugateK u₂=u₂ := by simp only [u₂,map_mul,map_add,map_ofNat,map_div₀,conjR0h,realx,rk]
  have eq : u₁^2+u₂^2+realInclusion (4*m.b^2)=0 := by
    have sq : s^2=realInclusion (m.a*m.b) * cap (realInclusion T) (realInclusion J) x := by
      rw [map_mul]
      exact t.sq
    have vu : realInclusion κ * quad (realInclusion T) (realInclusion J) x =
        4*realInclusion m.b^2*k h^2 := by
      rw [←t.vu,radius,←mul_assoc,mul_div_cancel₀ _ na]
      rfl
    unfold u₁ u₂
    rw [div_pow,div_pow,←add_div,mul_pow,mul_pow,←map_pow,←map_pow,Real.sq_sqrt n0,
      Real.sq_sqrt nt1,map_div₀,sq,←mul_assoc,div_mul_cancel₀ _ nc]
    apply mul_right_cancel₀ (pow_ne_zero 2 nk)
    rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 nk),zero_mul]
    simp only [map_mul,map_sub,map_ofNat,map_one,map_pow]
    unfold quad at vu
    unfold cap
    linear_combination -vu
  exact (not_le.mpr (mul_pos (by norm_num) (sq_pos_of_ne_zero (Input.bne m)))) (realPair0h ru₁ ru₂ _ eq)

end QSR.Integration.Ord.AxisField.Lower.HarmonicGw
