import RegularAE
import RealAE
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
namespace ConstAE
open FaceZ





open SmallAB EqualAD
variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F]
  {a b l p q r i k z : ℂ} {w x d : F}

theorem coefficients (na : a≠0) (tr : Transcendental ℂ w)
    (R : Rad (algebraMap ℂ F a) (algebraMap ℂ F b) (algebraMap ℂ F l) (algebraMap ℂ F p) (algebraMap ℂ F q) (algebraMap ℂ F r) (algebraMap ℂ F z) w x d)
    (H : Hop (algebraMap ℂ F (a*b)) (algebraMap ℂ F z) w x d)
    (lx : x=algebraMap ℂ F i+algebraMap ℂ F k*w) (ld : d=algebraMap ℂ F k*(-algebraMap ℂ F (a*b)-w^2)) :
    8*a*(z+4)*k+z*r2 a b l p r-8*a=0 ∧
    2*(z+4)*i-b*q*z=0 ∧
    -(4*a)*(z+4)*k*(a*b)+z*r0 a b l p r+4*a*(a*b)=0 ∧
    (10-14*z)*k+9*z*k^2+6*(z-1)=0 ∧
    (2-13*z+18*z*k)*i=0 ∧
    -(z-8)*k*(a*b)+9*z*i^2+2*(a*b)*(z-2)=0 := by
  rw [lx,ld] at R H
  have P : algebraMap ℂ F (8*a*(z+4)*k+z*r2 a b l p r-8*a)*w^2+
      algebraMap ℂ F (6*a*(2*(z+4)*i-b*q*z))*w+
      algebraMap ℂ F (-(4*a)*(z+4)*k*(a*b)+z*r0 a b l p r+4*a*(a*b))=0 := by
    unfold Rad r0 r1 r2 at R
    rw [map_mul (algebraMap ℂ F) a b] at R
    simp only [r0,r2,map_add,map_sub,map_mul,map_ofNat,map_pow,map_neg]
    linear_combination R
  have Q : algebraMap ℂ F ((10-14*z)*k+9*z*k^2+6*(z-1))*w^2+
      algebraMap ℂ F ((2-13*z+18*z*k)*i)*w+
      algebraMap ℂ F (-(z-8)*k*(a*b)+9*z*i^2+2*(a*b)*(z-2))=0 := by
    unfold Hop at H
    rw [map_mul (algebraMap ℂ F) a b] at H
    simp only [map_add,map_sub,map_mul,map_ofNat,map_pow,map_neg,map_one]
    linear_combination H
  obtain ⟨r2,r1,r0⟩ := quadTransN1r tr P
  exact ⟨r2,(mul_eq_zero.mp r1).resolve_left (mul_ne_zero (by norm_num) na),r0,quadTransN1r tr Q⟩

theorem classify {a b q : ℝ} (pc : 0<a*b) (nz : z≠0)
    (tr : Transcendental ℂ w)
    (R : Rad (algebraMap ℂ F (a:ℂ)) (algebraMap ℂ F (b:ℂ)) (algebraMap ℂ F l) (algebraMap ℂ F p) (algebraMap ℂ F (q:ℂ)) (algebraMap ℂ F r) (algebraMap ℂ F z) w x d)
    (H : Hop (algebraMap ℂ F ((a:ℂ)*(b:ℂ))) (algebraMap ℂ F z) w x d)
    (lx : x=algebraMap ℂ F i+algebraMap ℂ F k*w) (ld : d=algebraMap ℂ F k*(-algebraMap ℂ F ((a:ℂ)*(b:ℂ))-w^2)) :
    i=0 ∧ Choices z k ∧ (q:ℂ)=0 ∧ 2*(b:ℂ)*r=(a:ℂ)*((b:ℂ)*l-4) ∧
      4*p=12*k-12+8/z+2*(b:ℂ)*l-4 := by
  have na := Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul pc.ne')
  have nb := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul pc.ne')
  have nc := mul_ne_zero na nb
  obtain ⟨u,v,j,s,t,e⟩ := coefficients na tr R H lx ld
  have hi : i=0 := noIntercept (h:=b*q) pc nz (by rwa [Complex.ofReal_mul])
    (by rwa [Complex.ofReal_mul]) t s
  have hq : (q:ℂ)=0 := by
    rw [hi,mul_zero,zero_sub,neg_eq_zero] at v
    exact (mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_right nz)).resolve_left nb
  rw [hi,zero_pow (by decide : 2≠0),mul_zero,add_zero] at e
  have h0 : -(z-8)*k+2*(z-2)=0 := by
    apply mul_left_cancel₀ nc
    linear_combination e
  unfold r2 at u
  unfold r0 at j
  have hr : 2*(b:ℂ)*r=(a:ℂ)*((b:ℂ)*l-4) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (-3:ℂ)≠0) nz) nc)
    linear_combination 2*j+((a:ℂ)*(b:ℂ))*u
  refine ⟨hi,choices h0 s,hq,hr,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero na nz)
  have e0 := mul_div_cancel₀ (8:ℂ) nz
  linear_combination -u+z*hr+4*(a:ℂ)*h0-(a:ℂ)*e0

end ConstAE
end QSR.Integration.Ord.AxisField.Lower
