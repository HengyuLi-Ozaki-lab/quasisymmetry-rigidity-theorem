import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 74000

namespace Transport4c

open Polynomial

theorem quad {F : Type} [Field F] [Algebra ℂ F] {w : F}
    (tw : Transcendental ℂ w) {a b c : ℂ}
    (eq : algebraMap ℂ F a + w*(algebraMap ℂ F b+w*algebraMap ℂ F c) = 0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have peel (x : ℂ) (p : Polynomial ℂ) (h : C x+Polynomial.X*p=0) : x=0 ∧ p=0 := by
    have e := congrArg (Polynomial.eval 0) h
    simp only [eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,eval_zero] at e
    rw [e,map_zero,zero_add] at h
    exact ⟨e,(mul_eq_zero.mp h).resolve_left X_ne_zero⟩
  have h : C a+Polynomial.X*(C b+Polynomial.X*C c)=0 := by
    apply transcendental_iff.mp tw
    simp only [map_add,map_mul,aeval_C,aeval_X]
    exact eq
  obtain ⟨u,e⟩ := peel _ _ h
  obtain ⟨v,t⟩ := peel _ _ e
  exact ⟨u,v,C_eq_zero.mp t⟩

/-- Constant, linear and quadratic coefficients of the proposed SWIFT
test, with the opposite imaginary root used by Chart95. -/
noncomputable def c0 (a b l i₀ i₂ : ℝ) : ℂ := ↑(a*b*(b*l+2*i₀-9-4*b*i₂/a))
noncomputable def c1 (b l q i₁ p : ℝ) (i : ℂ) : ℂ :=
    (↑((1+2*p)*(3*l-q)) : ℂ)*i - ↑(6*b*i₁)
noncomputable def c2 (a b l i₀ i₂ p : ℝ) : ℂ := ↑(b*l-4*i₀+2*b*i₂/a+4+2*p)

theorem slice {a b l q i₀ i₁ i₂ p : ℝ} {i : ℂ}
    (ab : 0 < a*b) (sq : i^2 = -1) (pos : 0 ≤ p)
    (h : c0 a b l i₀ i₂=0 ∧ c1 b l q i₁ p i=0 ∧ c2 a b l i₀ i₂ p=0) :
    q=3*l ∧ i₁=0 ∧ i₀=b*l/2+(4*p-1)/6 ∧ i₂=a*l/2-a*(7-p)/(3*b) := by
  obtain ⟨ha,hb,hc⟩ := h
  have na := left_ne_zero_of_mul ab.ne'
  have nb := right_ne_zero_of_mul ab.ne'
  unfold c0 at ha
  unfold c1 at hb
  unfold c2 at hc
  have e0 := (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp ha)).resolve_left ab.ne'
  have e2 := Complex.ofReal_eq_zero.mp hc
  let x := (1+2*p)*(3*l-q)
  let y := 6*b*i₁
  have e : (x:ℂ)*i = (y:ℂ) := sub_eq_zero.mp hb
  have re : x^2+y^2=0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_zero,←e,mul_pow,sq]
    ring
  have x0 : x=0 := by nlinarith [sq_nonneg y]
  have y0 : y=0 := by nlinarith [sq_nonneg x]
  have u := (mul_eq_zero.mp x0).resolve_left (by linarith : 1+2*p ≠ 0)
  have v := (mul_eq_zero.mp y0).resolve_left (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) nb)
  refine ⟨(sub_eq_zero.mp u).symm,v,?_,?_⟩
  · linear_combination -e0/6 -e2/3
  · field_simp [na] at e0 e2
    field_simp [nb]
    linear_combination -2*e0-e2

end Transport4c
end QSR.Integration.Ord.AxisField.Lower

