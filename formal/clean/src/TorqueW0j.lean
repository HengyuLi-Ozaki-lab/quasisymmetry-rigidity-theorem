import ClockW0j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

noncomputable def ConeW0j (h : Ready u m) (O : ValuationSubring K) : Prop :=
  X h/k h ∈ O ∧ Reduces O (U h) 0 ∧ k h*U h ∈ O ∧ inc (torsion h)/k h∈O ∧
  ∃ d t, Reduces O (X h/k h) d ∧ Reduces O (inc (torsion h)/k h) t ∧
    1+4*t^2+4*d^2=0 ∧ (t=0 ↔ d^2 = -(1/4))

theorem torqueW0j (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (rat : RatiosW1i h O co) (ok : X h/k h ∈ O) : ConeW0j h O := by
  letI : CharZero (ResidueField O) := co.characteristic
  let a := putConstant co (m.a:ℂ)
  let A := algebraMap ℂ K (m.a:ℂ)
  let τ := inc (torsion h)
  have na : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have s : V76 h+2*A*τ = A*algebraMap ℂ K (m.lam:ℂ) - A^2*((k h)⁻¹)^2 := by
    dsimp [V76,S74,q68,A,τ]
    have z := shear_law h
    unfold U at z
    dsimp only at z
    field_simp at z ⊢
    apply mul_left_cancel₀ (pow_ne_zero 4 nk)
    linear_combination z
  have ms : V76 h+2*A*τ∈O := by
    rw [s]
    exact O.toSubring.sub_mem (O.toSubring.mul_mem (co _) (co _))
      (O.toSubring.mul_mem (O.pow_mem (co _) 2) (O.pow_mem (as_member st) 2))
  obtain ⟨d,z,md,hz,f,iffz⟩ := rat.1 ok
  have e := (smulW1f st ms).sub hz
  rw [show (k h)⁻¹*(V76 h+2*A*τ)-V76 h/k h=2*A*(τ/k h) by simp only [div_eq_mul_inv];ring,zero_sub] at e
  have tw : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have ra : Reduces O A a := co.specialize (m.a:ℂ)
  have zt := e.div (tw.mul ra) (mul_ne_zero two_ne_zero na)
  rw [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero (ra.nonzero na))] at zt
  let t := -z/(2*a)
  have eq : 2*a*t = -z := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero na)
  have kt : k h*U h = A*(τ/k h) := by
    change k h*(A*τ/k h^2) = _
    field_simp;ring
  have ku : k h*U h∈O := by rw [kt];exact as_member (ra.mul zt)
  have tiny := smulW1f st ku
  rw [←mul_assoc,inv_mul_cancel₀ nk,one_mul] at tiny
  refine ⟨ok,tiny,ku,as_member zt,d,t,md,zt,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 na)
    rw [mul_zero]
    linear_combination f + (2*a*t-z)*eq
  · rw [←iffz,←neg_eq_zero (a:=z),←eq,mul_eq_zero,or_iff_right (mul_ne_zero two_ne_zero na)]

end QSR.Integration.Ord.AxisField.Lower
