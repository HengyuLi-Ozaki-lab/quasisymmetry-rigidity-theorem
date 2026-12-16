import Assembly81
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

/-- First-order elimination at the non-null position with null velocity.
E is the normalized slope of η k² divided by a. The equations here
are explicit hypotheses until transferred from the true rows. -/
theorem line82 {F : Type} [Field F] [CharZero F]
    {x y i p d₂ q₂ d₃ q₃ d₄ q₄ E : F} (ii : i^2=-1)
    (np : p ≠ 0) (nn : x^2+y^2 ≠ 0)
    (P₁ : 6*i*p*d₂+6*p*q₂+2*x*d₃+2*y*q₃+2*p^2*(13*x+5*i*y)*E=0)
    (P₂ : 8*i*p*d₃+8*p*q₃+2*x*d₄+2*y*q₄+36*i*p^3*E=0)
    (H₀ : 2*p*d₂-2*i*p*q₂+2*y*d₃-2*x*q₃-3*i*p^2*(5*x+i*y)*E=0)
    (G₀ : 2*i*p*d₃+2*p*q₃+9*i*p^3*E=0)
    (G₁ : 2*i*p*d₄+2*p*q₄=0) :
    2*(i*d₃+q₃) = -9*i*p^2*E ∧ 2*(i*d₂+q₂) = -p*(8*x+i*y)*E ∧
      d₃ = -p^2*E ∧ d₄=0 ∧ q₄=0 := by
  have ni : i ≠ 0 := by intro hi; rw [hi] at ii; norm_num at ii
  have nz : x-i*y ≠ 0 := by
    have a : (x-i*y)*(x+i*y) = x^2+y^2 := by linear_combination -y^2*ii
    exact left_ne_zero_of_mul (a.symm ▸ nn)
  have J : 2*(i*d₃+q₃) = -9*i*p^2*E := by
    apply mul_left_injective₀ np
    linear_combination G₀
  have A : 2*(i*d₂+q₂) = -p*(8*x+i*y)*E := by
    apply mul_left_injective₀ (show 4*i*p ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) ni) np)
    linear_combination i*P₁ - H₀ - (x+i*y)*J + (2*p*d₂+2*y*d₃)*ii
  have dn : 2*(x-i*y) ≠ 0 := mul_ne_zero two_ne_zero nz
  have d : d₃ = -p^2*E := by
    apply mul_left_injective₀ dn
    linear_combination P₁ - 3*p*A - y*J
  have T : 2*(i*d₄+q₄)=0 := by
    apply mul_left_injective₀ np
    linear_combination G₁
  have M : d₄=0 := by
    apply mul_left_injective₀ dn
    linear_combination P₂ - 4*p*J - y*T
  refine ⟨J,A,d,M,?_⟩
  linear_combination T/2 - i*M

end QSR.Integration.Ord.AxisField.Lower
