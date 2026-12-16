import Escape83
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

/-- Frozen radial principal parts, listed explicitly so that the transfer
to a genuine pole has no implicit solvability requirement. -/
theorem radial_top83 {F : Type} [Field F] [CharZero F] {d p f q z r M N L : F}
    (P : 2*d^2+2*f+2*p^2=0)
    (P₁ : 6*d*f+6*p*q+2*z=0)
    (P₂ : 2*M+8*d*z+6*f^2+8*p*r+6*q^2=0)
    (P₃ : 2*L+10*M*d+10*N*p+20*f*z+20*q*r=0)
    (H : -2*d*q+2*f*p-2*r=0)
    (H₁ : -2*N-4*d*r+4*p*z=0)
    (G : 2*d*z+2*f^2+2*p*r+2*q^2=0)
    (B : 22*M-288*d^4-72*d^2*f-204*d^2*p^2+666*d*p*q+308*d*z-60*f^2-
      174*f*p^2+84*p^4+214*p*r+72*q^2=0)
    (B₁ : 22*L+396*M*d+278*N*p-288*d^5-1296*d^3*f-252*d^3*p^2+
      1134*d^2*p*q+852*d^2*z-324*d*f^2-858*d*f*p^2+36*d*p^4+1858*d*p*r+
      882*d*q^2+438*f*p*q+188*f*z+1248*p^3*q-168*p^2*z+358*q*r=0) :
    d^2+p^2=0 ∧ f=0 ∧ q=0 ∧ z=0 ∧ r=0 ∧ M=0 ∧ N=0 ∧ L=0 := by
  have ff : f= -d^2-p^2 := by linear_combination P/2
  have zz : z= -3*d*f-3*p*q := by linear_combination P₁/2
  have rr : r= -d*q+f*p := by linear_combination -H/2
  have mm : M= -4*d*z-3*f^2-4*p*r-3*q^2 := by linear_combination P₂/2
  have nn : N= -2*d*r+2*p*z := by linear_combination -H₁/2
  have ll : L= -5*M*d-5*N*p-10*f*z-10*q*r := by linear_combination P₃/2
  rw [ll,nn,mm,rr,zz,ff] at B₁
  rw [mm,rr,zz,ff] at B
  rw [rr,zz,ff] at G
  obtain ⟨n,hq⟩ := escape83 (d:=d) (p:=p) (q:=q)
    (by linear_combination G/2) (by linear_combination B/6) (by linear_combination -B₁/6)
  have hf : f=0 := by linear_combination ff-n
  simp only [hf,hq,mul_zero,zero_mul,zero_sub,neg_zero,sub_zero,add_zero,
    zero_pow (by decide : 2 ≠ 0)] at zz rr
  simp only [zz,rr,hf,hq,mul_zero,zero_mul,zero_sub,neg_zero,sub_zero,add_zero,
    zero_pow (by decide : 2 ≠ 0)] at nn mm
  simp only [nn,mm,hf,hq,zz,rr,mul_zero,zero_mul,zero_sub,neg_zero,add_zero,sub_zero] at ll
  exact ⟨n,hf,hq,zz,rr,mm,nn,ll⟩

end QSR.Integration.Ord.AxisField.Lower
