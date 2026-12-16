import MappingTF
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
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {F : Type} [Field F] [CharZero F]

theorem positive {y : F} (r : PosIW1i y) (s : PosIW1i (2-y)) :
    144*y*(y-3)*(y+2)*(20*y^3-228*y^2+315*y+1350)≠0 := by
  obtain ⟨q,hq,rfl⟩ := r
  obtain ⟨l,hl,g⟩ := s
  have hf : 2-q=l := by exact_mod_cast g
  have p : 20*q^3-228*q^2+315*q+1350>0 := by
    have hcube : 0<q^3 := by positivity
    nlinarith [mul_pos (show 0<2-q by linarith) (show 0<2+q by positivity)]
  have z : 144*q*(q-3)*(q+2)*(20*q^3-228*q^2+315*q+1350)≠0 := by
    apply mul_ne_zero _ p.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq.ne')
      (by linarith)) (by linarith)
  exact_mod_cast z

theorem nonsingular {P B Q d : F} (pd : PosIW1i d) (sd : PosIW1i (2-d))
    (u : 2*P=d*B)
    (r : (10*d^2-19*d-123)*P - 45*B + (-144*d^2-72*d+432)*Q = 0)
    (h : (10*d^3-169*d^2+447*d+774)*P - 540*B + (144*d^3-936*d^2+1296*d+5184)*Q = 0) :
    P=0 ∧ B=0 ∧ Q=0 := by
  have a : (d*(10*d^2-19*d-123)-90)*B+2*(-144*d^2-72*d+432)*Q=0 := by
    linear_combination 2*r-(10*d^2-19*d-123)*u
  have b : (d*(10*d^3-169*d^2+447*d+774)-1080)*B+2*(144*d^3-936*d^2+1296*d+5184)*Q=0 := by
    linear_combination 2*h-(10*d^3-169*d^2+447*d+774)*u
  have z : B=0 := by
    apply mul_left_cancel₀ (positive pd sd)
    linear_combination (144*d^3-936*d^2+1296*d+5184)*a-(-144*d^2-72*d+432)*b
  have t : Q=0 := by
    apply mul_left_cancel₀ (positive pd sd)
    linear_combination ((d*(10*d^2-19*d-123)-90)*b-(d*(10*d^3-169*d^2+447*d+774)-1080)*a)/2
  rw [z,mul_zero] at u
  exact ⟨(mul_eq_zero.mp u).resolve_left two_ne_zero,z,t⟩

theorem full_rank {a b l p r χ ι A B C d : F} (na : a≠0) (nc : χ≠0) (ii : ι^2= -1)
    (ξ : 2*a*b*l-8*a*p-31*a+4*b*r=0)
    (pd : PosIW1i d) (sd : PosIW1i (2-d)) (u : d*B=2*A*χ)
    (R : -(10*A*a*χ*d^2-19*A*a*χ*d-123*A*a*χ-6*B*a*b*l+24*B*a*p+48*B*a-12*B*b*r-
      144*C*ι*a*d^2-72*C*ι*a*d+432*C*ι*a)/6+5*A*a*χ*(d+3)*(2*d-5)/6*(ι^2+1)=0)
    (H : -a^2*(10*A*ι*χ*d^3-169*A*ι*χ*d^2+447*A*ι*χ*d+774*A*ι*χ-540*B*ι-
      144*C*d^3+936*C*d^2-1296*C*d-5184*C)/2=0) :
    A=0 ∧ B=0 ∧ C=0 := by
  rw [ii,neg_add_cancel,mul_zero,add_zero] at R
  have r0 : (10*d^2-19*d-123)*(A*χ)-45*B+(-144*d^2-72*d+432)*(ι*C)=0 := by
    apply mul_left_cancel₀ na
    linear_combination -6*R+3*B*ξ
  have h0 : (10*d^3-169*d^2+447*d+774)*(A*χ)-540*B+
      (144*d^3-936*d^2+1296*d+5184)*(ι*C)=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 na)
    linear_combination 2*ι*H+a^2*((10*d^3-169*d^2+447*d+774)*(A*χ)-540*B)*ii
  have ni : ι≠0 := by intro z; rw [z,zero_pow (by decide : 2≠0)] at ii; exact neg_ne_zero.mpr one_ne_zero ii.symm
  obtain ⟨f,g,h⟩ := nonsingular pd sd (by linear_combination -u) r0 h0
  exact ⟨(mul_eq_zero.mp f).resolve_right nc,g,(mul_eq_zero.mp h).resolve_left ni⟩

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
