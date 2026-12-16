import Rate0x

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Spectrum0x
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}


noncomputable def P (h : Ready u m) := q68 h*U₀ h + Z₀ h

theorem P_mem (h : Ready u m) : P h∈intrinsic h := by
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have ma : realInclusion m.a∈intrinsic h := (intrinsic h).algebraMap_mem (m.a:ℂ)
  have mc : q68 h∈intrinsic h := mul_mem ma ((intrinsic h).algebraMap_mem (m.b:ℂ))
  exact add_mem (mul_mem mc (pow_mem mk 2))
    (div_mem (add_mem (pow_mem (mass_mem h) 2) (pow_mem ma 2)) (pow_mem mk 2))

theorem P_expand (h : Ready u m) :
    P h = U₀ h*(q68 h+W h^2) + (realInclusion m.a)^2/U₀ h := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  unfold P Z₀ K₀ mass U₀
  field_simp
  ring

theorem conic (h : Ready u m) :
    (mass h)^2 = P h*U₀ h - q68 h*(U₀ h)^2 - (realInclusion m.a)^2 := by
  have n : U₀ h ≠ 0 := pow_ne_zero 2 (inc_ne (curvature_nonzero h))
  unfold P Z₀ K₀
  field_simp
  ring

theorem dP (h : Ready u m) :
    δ (P h) = (2*X h-2*W h)*P h +
      (2*W h*realInclusion m.a*(realInclusion m.lam-2*torque h) -
        4*X h*(realInclusion m.a)^2*(k h)⁻¹^2) := by
  let a := realInclusion m.a
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have cn : δ (realInclusion m.a)=0 := Derivation.map_algebraMap δ (m.a:ℂ)
  have hd : δ (W h) = a*realInclusion m.lam/k h^2 - a^2/k h^4 -
        2*(a*torque h/k h^2)-q68 h-W h^2 := by
    have law : δ (W h)+q68 h+W h^2=
        a*realInclusion m.lam/k h^2-a^2/k h^4-2*(a*torque h/k h^2) := shear_law h
    linear_combination law
  rw [P_expand,div_eq_mul_inv,map_add,Derivation.leibniz,Derivation.leibniz,
    map_add,qzero,du,Derivation.leibniz_inv,du]
  rw [show δ ((W h)^2)=2*W h*δ (W h) by
        rw [pow_two,Derivation.leibniz,smul_eq_mul];ring,
      show δ ((realInclusion m.a)^2)=0 by
        rw [pow_two,Derivation.leibniz,cn,smul_zero,add_zero],hd]
  simp only [smul_eq_mul,U₀,a]
  exact unscaledLaw nk

theorem dP1 (h : Ready u m) :
    δ (P h/k h) = (X h-2*W h)*(P h/k h) +
      (2*W h*realInclusion m.a*(realInclusion m.lam*(k h)⁻¹-2*(torque h/k h)) -
        4*X h*(realInclusion m.a)^2*(k h)⁻¹^3) := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rw [div_eq_mul_inv,Derivation.leibniz,dP,Derivation.leibniz_inv]
  simp only [smul_eq_mul]
  rw [add_comm (P h * _)]
  simpa only [div_eq_mul_inv] using (scaledLaw (x:=X h) (g:=δ (k h)) (p:=P h) (w:=W h) (a:=realInclusion m.a) (t:=torque h) (l:=realInclusion m.lam) nk rfl)

end QSR.Integration.Ord.AxisField.Lower.Spectrum0x
