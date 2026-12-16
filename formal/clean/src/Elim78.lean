import Cost78
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
variable {F : Type} [Field F] [CharZero F] {a b s p q r d f g : F}

theorem elim78 (na : a ≠ 0)
    (e1 : 2*b^2*(s*q+p^2)+8*a^2*(f+d^2)=0)
    (e2 : 2*b^2*(s*r+3*p*q)+8*a^2*(g+3*d*f)=0)
    (e3 : -2*(-r-d*q+f*p+g*s)=0)
    (e4 : 2*b^2*(p*r+q^2)+8*a^2*(d*g+f^2)=0)
    (zero : b = 0) : d=0 ∧ f=0 ∧ g=0 ∧ r=0 := by
  subst b
  have nz : 8*a^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ na)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_add] at e1 e2 e4
  have ef := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e1).resolve_left nz)
  have eg := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e2).resolve_left nz)
  have last := (mul_eq_zero.mp e4).resolve_left nz
  rw [eg,ef] at last
  have e : 4*d^4 = 0 := by linear_combination last
  have zd : d = 0 := by
    by_contra nd
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ nd)) e
  subst d
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,neg_zero] at ef eg
  subst f
  subst g
  refine ⟨rfl,rfl,rfl,?_⟩
  linear_combination e3 / 2

/-- For X=(2a,bs), U=(2ad,bp), V=(2af,bq), T=(2ag,br), the weights
of the four equations in the doubled identity are X·V, X·U,
2ab det(X,U), and −X·X. No division by a or b occurs. -/
theorem gram78
    (e1 : 2*b^2*(s*q+p^2)+8*a^2*(f+d^2)=0)
    (e2 : 2*b^2*(s*r+3*p*q)+8*a^2*(g+3*d*f)=0)
    (e3 : -2*(-r-d*q+f*p+g*s)=0)
    (e4 : 2*b^2*(p*r+q^2)+8*a^2*(d*g+f^2)=0) :
    4*(4*a^2*d+b^2*s*p)*(4*a^2*d*f+b^2*p*q)=(2*a*b*(s*f-q))^2 := by
  apply mul_left_cancel₀ (show (2:F) ≠ 0 by norm_num)
  linear_combination (4*a^2*f+b^2*s*q)*e1 + (4*a^2*d+b^2*s*p)*e2 +
    (4*a^2*b^2*(p-s*d))*e3 - (4*a^2+b^2*s^2)*e4

end QSR.Integration.Ord.AxisField.Lower
