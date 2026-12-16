import Poly81
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

set_option maxHeartbeats 90000000
theorem rotate81 {F : Type} [Field F] [CharZero F]
    {a b w l u v x s p d f : F} (na : a ≠ 0) (nx : x ≠ 0) (np : p ≠ 0)
    (nn : x^2+s^2≠0) (orth : x^2*d+s*p=0) (acc : x^2*f+p^2=0)
    (eq : poly81 a b w l u v x s (x*d) p (x*f) (s*f) (x*(d*f)) (p*f) (x*f^2) (s*f^2) = 0) :
    False := by
  let t := p / x
  have p0 : p = x*t := (mul_div_cancel₀ _ nx).symm
  have d0 : x*d = -s*t := by
    apply mul_left_injective₀ nx
    linear_combination orth - s*p0
  have f0 : f = -t^2 := by
    apply mul_left_injective₀ (pow_ne_zero 2 nx)
    linear_combination acc - (p+x*t)*p0
  have out : x^3 * poly81 a b w l u v x s (x*d) p (x*f) (s*f) (x*(d*f)) (p*f) (x*f^2) (s*f^2) =
      6*a*p^4*(x^2+s^2)^2 := by
    rw [← mul_assoc x d f,d0,f0,p0]
    unfold poly81 val81_0 val81_1 val81_2 val81_3 val81_4 val81_5 val81_6 val81_7 val81_8 val81_9 val81_10 val81_11 val81_12
    ring
  rw [eq,mul_zero] at out
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) na) (pow_ne_zero 4 np))
    (pow_ne_zero 2 nn) out.symm

end QSR.Integration.Ord.AxisField.Lower
