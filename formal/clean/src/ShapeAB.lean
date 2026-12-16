import SquareAB
import ReadAB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace SmallAB
open FaceZ



open Polynomial in
theorem cubic {F : Type} [Field F] [Algebra ℂ F] {w : F}
    (tr : Transcendental ℂ w) (a b c d f g j i z : ℂ) {x : F}
    (eq : x = algebraMap ℂ F i + algebraMap ℂ F z * w)
    (top : residual (algebraMap ℂ F a) (algebraMap ℂ F b) (algebraMap ℂ F c)
      (algebraMap ℂ F d) (algebraMap ℂ F f) (algebraMap ℂ F g) (algebraMap ℂ F j) x w=0) :
    a*i^2+b*i+d=0 ∧ 2*a*i*z+b*z+c*i+f=0 ∧ a*z^2+c*z+g=0 ∧ j=0 := by
  let p : Polynomial ℂ := C (a*i^2+b*i+d)+C (2*a*i*z+b*z+c*i+f)*Polynomial.X+
    C (a*z^2+c*z+g)*Polynomial.X^2+C j*Polynomial.X^3
  have k : p=0 := by
    apply inj tr
    simp only [p,map_zero,map_add,map_mul,map_pow,aeval_C,aeval_X,map_ofNat]
    unfold residual at top
    rw [eq] at top
    linear_combination top
  have l (n : ℕ) := by
    have q := congrArg (fun u : Polynomial ℂ => u.coeff n) k
    simp only [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at q
    exact q
  exact ⟨by simpa using l 0,by simpa using l 1,by simpa using l 2,by simpa using l 3⟩

noncomputable def labels (a b l Kp p q r₂ m0 m1 m2 f0 f1 f2 f3 z : ℂ) : Prop :=
  b*l-2*b*r₂/a=4 ∧ q=0 ∧ a*f1-3*a*m1-b*f3=0 ∧
  Kp*a*b=2*a*p+2*a*m0-4*a+2*b*m2 ∧
  6*a*f0= -3*a*b*l+12*a*z^2+8*a*z+12*a*m0+18*a+6*b*f2-24*b*m2

theorem shape (a b l Kp p q r₂ m0 m1 m2 f0 f1 f2 f3 i z : ℂ)
    (na : a≠0) (nb : b≠0)
    (hx : 2*z=1-b*l/4+p-b*r₂/(2*a)) (hi : 3*i=3*b*q/2)
    (hz : z*(a*b)+(a*b+b^2*r₂-a*b*p/2-a*b^2*l/4)=0)
    (dom : pol0 a*i^2+pol1 a b q*i+pol3 a b l Kp p q r₂ m0 m2 f0 f2=0 ∧
      2*pol0 a*i*z+pol1 a b q*z+pol2 a b l p r₂*i+pol4 a b l p q r₂ m1 f1 f3=0 ∧
      pol0 a*z^2+pol2 a b l p r₂*z+pol5 a b l Kp p q r₂ m0 m2 f0 f2=0 ∧
      pol6 a b l p q r₂ m1 f1 f3=0) :
    i=0 ∧ labels a b l Kp p q r₂ m0 m1 m2 f0 f1 f2 f3 z := by
  have eq : 4*a*z=2*a-a*b*l/2+2*a*p-b*r₂ := by
    have h := div_mul_cancel₀ (b*r₂) (mul_ne_zero (show (2:ℂ) ≠ 0 by norm_num) na)
    linear_combination 2*a*hx - h
  have rel : a*b*l-2*b*r₂=4*a := by
    apply mul_left_cancel₀ nb
    linear_combination (2/3)*b*eq - (8/3)*hz
  have h₀ : b*l-2*b*r₂/a=4 := by field_simp;linear_combination rel
  have p0 : p=2*z-2+b*l/2 := by
    apply mul_left_cancel₀ na
    linear_combination -eq/2 - rel/4
  have iv : i=b*q/2 := by linear_combination hi/3
  rw [p0,iv] at dom
  obtain ⟨e0,e1,e2,e3⟩ := dom
  unfold pol0 pol1 pol2 pol4 at e1
  unfold pol6 at e3
  have v : q=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 na) nb)
    linear_combination -e1/96 - a*b*e3/32 - 15*a*b*q*rel/32
  refine ⟨by rw [iv,v,mul_zero,zero_div],h₀,v,?_,?_,?_⟩
  · rw [v] at e3
    linear_combination e3/72
  all_goals
    rw [v] at e0 e2
    unfold pol0 pol1 pol3 at e0
    unfold pol0 pol2 pol5 at e2
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 na) nb)
  · rw [p0]
    linear_combination e0/48+a*b*e2/144 + a*b*(-3*a*b*l-5*a+6*b*r₂)*rel/12
  linear_combination -e0/24-a*b*e2/24 - a*b*(-3*a*b*l-12*a*z-7*a+6*b*r₂)*rel/2

end SmallAB
end QSR.Integration.Ord.AxisField.Lower
