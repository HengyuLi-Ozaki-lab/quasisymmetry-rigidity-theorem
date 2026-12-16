import PhysicalTN
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTN
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL CommonTM
variable {r : Remaining} {χ : ℂ} {c g d j : ℝ}


theorem realD (r : ℝ) : δ (realInclusion r)=0 := δ.map_algebraMap _

theorem mass_ode (nw : W h≠0)
    (law : δ (U₀ h)= -2*mass h) (f : energy h c 0=realInclusion j) :
    δ (mass h)= -3*(U₀ h)^2/realInclusion c+2*q68 h*U₀ h-realInclusion j := by
  have u : U₀ h≠0 := pow_ne_zero _ (inc_ne (curvature_nonzero h))
  have ny : mass h≠0 := mul_ne_zero u nw
  have q := shape f
  rw [map_zero,zero_add,div_eq_mul_inv] at q
  have t := congrArg δ q
  simp only [map_sub,map_add,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_inv,realD,qzero,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat,pow_one,law] at t
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:K)≠0) ny)
  linear_combination t

theorem torque_identity (nw : W h≠0)
    (law : δ (U₀ h)= -2*mass h) (f : energy h c 0=realInclusion j) :
    2*realInclusion m.a*torque h=realInclusion m.a*realInclusion m.lam-
      2*realInclusion j+2*(realInclusion m.a)^2/U₀ h := by
  have u : U₀ h≠0 := pow_ne_zero _ (inc_ne (curvature_nonzero h))
  have wr := shape f
  rw [map_zero,zero_add] at wr
  have y : mass h=U₀ h*W h := rfl
  have dy := mass_ode nw law f
  rw [y,Derivation.leibniz,smul_eq_mul,smul_eq_mul,law,y] at dy
  rw [y] at wr
  have sl : δ (W h)+q68 h+W h^2=realInclusion m.a*realInclusion m.lam/U₀ h-
      (realInclusion m.a)^2/(U₀ h)^2-2*(realInclusion m.a*torque h/U₀ h) := by
    rw [U₀,←pow_mul]
    exact shear_law h
  have q : U₀ h^2*(δ (W h)+q68 h+W h^2) =
      U₀ h*realInclusion m.a*realInclusion m.lam-(realInclusion m.a)^2-
        2*realInclusion m.a*torque h*U₀ h := by
    rw [sl]
    field_simp
    ring
  apply mul_left_cancel₀ u
  rw [mul_add,mul_div_cancel₀ _ u]
  linear_combination q-U₀ h*dy-3*wr

theorem beta_identity (s : Site h r O χ) (rows : FieldRows h r) (out : k h∉O)
    (law : δ (U₀ h)= -2*mass h) (f : energy h c 0=realInclusion j) :
    2*j=m.a*(m.lam-2*beta m r χ) ∧
    torque h=realInclusion (beta m r χ)+realInclusion m.a/U₀ h := by
  have nw := right_ne_zero_of_mul_eq_one s.part
  have nc : realInclusion m.a≠0 := (map_ne_zero _).mpr m.a_ne
  have t := torque_identity nw law f
  have tiny : Reduces O ((U₀ h)⁻¹) 0 := by
    have e := (small_iff (inv_ne_zero (inc_ne (curvature_nonzero h)))).mpr
      (by rwa [inv_inv])
    rw [U₀,←inv_pow]
    simpa only [zero_pow (by decide : (2:ℕ)≠0)] using e.pow 2
  have b := (s.base rows).1
  rw [rawT,pow_zero,one_mul,Function.iterate_zero_apply] at b
  have l := ((num O 2).mul (s.co.specialize (m.a:ℂ))).mul b
  have y := (((s.co.specialize (m.a:ℂ)).mul (s.co.specialize (m.lam:ℂ))).sub
    ((num O 2).mul (s.co.specialize (j:ℂ)))).add
      (((num O 2).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul tiny)
  simp only [Nat.cast_ofNat,mul_zero,add_zero] at l y
  rw [div_eq_mul_inv] at t
  change Reduces O (2*realInclusion m.a*torque h) _ at l
  rw [t] at l
  have d := l.unique y
  have eq : 2*j=m.a*(m.lam-2*beta m r χ) := by
    apply ((putConstant s.co).comp Complex.ofRealHom).injective
    have conv (x : ℝ) : Complex.ofRealHom x=(x:ℂ) := rfl
    simp only [map_mul,map_sub,map_ofNat,RingHom.comp_apply,conv]
    linear_combination d
  have cmp := congrArg realInclusion eq
  simp only [map_mul,map_sub,map_ofNat] at cmp
  refine ⟨eq,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:K)≠0) nc)
  linear_combination t-cmp

end CommonTN
end QSR.Integration.Ord.AxisField.Lower
