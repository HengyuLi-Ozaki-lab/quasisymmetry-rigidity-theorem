import Assembly82
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

/-- The frozen radial first variation has trivial kernel on either null
velocity line. This lemma takes the listed row equations as hypotheses. -/
theorem radial_slope83 {F : Type} [Field F] [CharZero F]
    {i p c f q z r M N L e : F}
    (ii : i^2= -1) (np : p ≠ 0)
    (P : 2*c-7*i*e*p+2*f=0)
    (P₁ : 26*e*p^2+6*i*f*p+6*p*q+2*z=0)
    (P₂ : 2*M+36*i*e*p^3+8*p*r+8*i*p*z=0)
    (P₃ : 2*L+10*i*M*p+10*N*p=0)
    (H : -15*i*e*p^2+2*f*p-2*i*p*q-2*r=0)
    (G : 9*i*e*p^3+2*p*r+2*i*p*z=0)
    (G₁ : 2*i*M*p+2*N*p=0)
    (B : 22*M+372*c*p^2+1975*i*e*p^3-102*f*p^2+666*i*p^2*q+214*p*r+308*i*p*z=0)
    (B₁ : 22*L+396*i*M*p+278*N*p+324*i*c*p^3-5897*e*p^4+438*i*f*p^3+
      114*p^3*q+1858*i*p^2*r-1020*p^2*z=0) :
    c=0 ∧ f=0 ∧ q=0 ∧ z=0 ∧ r=0 ∧ M=0 ∧ N=0 ∧ L=0 ∧ e=0 := by
  obtain ⟨J,A,dz,hM,hN⟩ := line82 (x:=1) (y:=0) (d₂:=f) (q₂:=q)
    (d₃:=z) (q₃:=r) (d₄:=M) (q₄:=N) (E:=e) ii np (by norm_num)
    (by linear_combination P₁) (by linear_combination P₂) (by linear_combination H)
    (by linear_combination G) (by linear_combination G₁)
  have hL : L=0 := by linear_combination P₃/2 - 5*i*p*hM - 5*p*hN
  have hr : r= -7*i*e*p^2/2 := by linear_combination J/2-i*dz
  have hq : q= -4*e*p-i*f := by linear_combination A/2
  have hc : c= 7*i*e*p/2-f := by linear_combination P/2
  have hf : f=37*i*e*p/16 := by
    apply mul_left_injective₀ (show 192*p^2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ np))
    rw [hM,hc,hq,hr,dz] at B
    linear_combination B + 666*f*p^2*ii
  have he : e=0 := by
    apply mul_left_injective₀ (show 36*p^4 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ np))
    rw [hL,hM,hN,hc,hq,hr,dz,hf] at B₁
    ring_nf at B₁
    rw [ii] at B₁
    linear_combination B₁
  subst e
  simp only [mul_zero,zero_mul,zero_div,neg_zero] at hf hr dz
  simp only [hf,mul_zero,zero_mul,zero_sub,sub_zero,zero_div] at hq hc
  exact ⟨hc,hf,hq,dz,hr,hM,hN,hL,rfl⟩

end QSR.Integration.Ord.AxisField.Lower
