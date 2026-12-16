import PhysGc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGb Time0s
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 65000
attribute [local instance] czW1f

section
variable {F : Type} [Field F] [CharZero F] {x y v : F}

theorem no_fast (pr : PosIW1i v) (e : -2*(8*v^2+7*v+3)=0) : False := by
  obtain ⟨u,hu,rfl⟩ := pr
  have nz : (8*u^2+7*u+3:ℚ) ≠ 0 := by positivity
  have q : ((8*u^2+7*u+3:ℚ):F) ≠ 0 := Rat.cast_ne_zero.mpr nz
  push_cast at q
  exact mul_ne_zero (by norm_num : (-2:F)≠0) q e

theorem no_linear (u : ℚ) (e : 4*x*(2*(u:F)^2+(u:F)-8)=0) : x=0 := by
  have ns : ¬ IsSquare (65:ℚ) := by
    rw [Rat.isSquare_ofNat_iff]
    rintro ⟨i,hi⟩
    by_cases h : i ≤ 8
    · have z := Nat.mul_self_le_mul_self h;omega
    have z := Nat.mul_self_le_mul_self (show 9 ≤ i by omega)
    omega
  have nz : 2*u^2+u-8 ≠ 0 := fun q => ns ⟨4*u+1,by linear_combination -8*q⟩
  have f : ((2*u^2+u-8:ℚ):F)≠0 := Rat.cast_ne_zero.mpr nz
  push_cast at f
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right f)).resolve_left (by norm_num)

theorem no_linearT (pr : PosIW1i v) (e : -2*y*(2*v+7)*(v^2+5*v-4)=0) : y=0 := by
  obtain ⟨u,hu,rfl⟩ := pr
  have ns : ¬ IsSquare (41:ℚ) := by
    rw [Rat.isSquare_ofNat_iff]
    rintro ⟨i,hi⟩
    by_cases h : i ≤ 6
    · have z := Nat.mul_self_le_mul_self h;omega
    have z := Nat.mul_self_le_mul_self (show 7 ≤ i by omega)
    omega
  have nz : u^2+5*u-4 ≠ 0 := fun q => ns ⟨2*u+5,by linear_combination -4*q⟩
  have f : ((u^2+5*u-4:ℚ):F)≠0 := Rat.cast_ne_zero.mpr nz
  have g : ((2*u+7:ℚ):F)≠0 := Rat.cast_ne_zero.mpr (by positivity)
  push_cast at f g
  have val := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right f)).resolve_right g
  exact (mul_eq_zero.mp val).resolve_left (by norm_num)
end

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e s t γ : K} {κ : ResidueField O}

theorem strict_scale (g : Chart h O e κ) (mg : γ∈intrinsic h) (ng : γ≠0)
    (sg : Reduces O γ 0) :
    ∃ d, PosIW1i d ∧ Reduces O (e*δ γ/γ) (-d) := by
  obtain ⟨v,rv⟩ : ∃ v, Reduces O (e*δ γ/γ) v := ⟨_,Reduces.self (⟨_,g.lg _ mg⟩:O)⟩
  exact ⟨-v,g.strict _ mg ng sg v rv, by rwa [neg_neg]⟩

theorem choose_scale (g : Chart h O e κ) (te : Reduces O (e * torque h) 0)
    (bad : ¬ (X h∈O ∧ torque h∈O)) :
    ∃ γ : K, γ∈intrinsic h ∧ γ≠0 ∧ Reduces O γ 0 ∧ Reduces O (e/γ) 0 ∧
      γ*X h∈O ∧ γ*torque h∈O ∧ (γ*X h=1 ∨ γ*torque h=1) := by
  have xm := xmem h
  have tm := torsion_mem h
  by_cases a : X h∉O ∧ torque h/X h∈O
  · have nx : X h≠0 := fun z => a.1 (z.symm ▸ O.zero_mem)
    have inv : Reduces O (X h)⁻¹ 0 := (small_iff (inv_ne_zero nx)).mpr (by rw [inv_inv];exact a.1)
    refine ⟨(X h)⁻¹,inv_mem xm,inv_ne_zero nx,inv,?_,?_,?_,.inl (inv_mul_cancel₀ nx)⟩
    · rw [div_inv_eq_mul];exact g.hx
    · rw [inv_mul_cancel₀ nx];exact O.one_mem
    rw [mul_comm,←div_eq_mul_inv];exact a.2
  have ot : torque h∉O := by
    intro mt
    have xo : X h∉O := fun mx => bad ⟨mx,mt⟩
    exact a ⟨xo,by rw [div_eq_mul_inv];exact O.toSubring.mul_mem mt ((O.mem_or_inv_mem (X h)).resolve_left xo)⟩
  have nt : torque h≠0 := fun z => ot (z.symm ▸ O.zero_mem)
  have inv : Reduces O (torque h)⁻¹ 0 := (small_iff (inv_ne_zero nt)).mpr (by rw [inv_inv];exact ot)
  refine ⟨(torque h)⁻¹,inv_mem tm,inv_ne_zero nt,inv,?_,?_,?_,.inr (inv_mul_cancel₀ nt)⟩
  · rw [div_inv_eq_mul];exact te
  · by_cases mx : X h∈O
    · exact O.toSubring.mul_mem (as_member inv) mx
    have b := (O.mem_or_inv_mem (torque h/X h)).resolve_left (fun i => a ⟨mx,i⟩)
    rw [inv_div,div_eq_mul_inv,mul_comm] at b
    exact b
  rw [inv_mul_cancel₀ nt];exact O.one_mem

end QSR.Integration.Ord.AxisField.Lower.ShearGc
