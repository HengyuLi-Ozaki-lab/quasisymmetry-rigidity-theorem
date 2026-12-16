import Assembly79

/-! In the regular chart the two branches have different rates of change
of the common scale. Only the nonzero-acceleration branch needs division
by the position norm. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

theorem regular80 {F : Type} [Field F] [CharZero F] {a b s p d f z q t l : F}
    (na : a ≠ 0) (nb : b ≠ 0) (ns : s ≠ 0) (np : p ≠ 0)
    (e1 : 2*b^2*(s*q+p^2)+8*a^2*(f+d^2)=0)
    (clock : q+l*p=0)
    (old : 4*a^2+b^2*s^2 ≠ 0 → s*f=q ∧ z=d*f ∧ t=p*f ∧
      (f=0 ∨ 4*a^2*d+b^2*s*p=0) ∧ (f=0 → 4*a^2*d^2+b^2*p^2=0))
    (no : (2*a/b)^2+s^2 ≠ 0) :
    let x := 2*a/b
    d ≠ 0 ∧ ((f=0 ∧ q=0 ∧ z=0 ∧ t=0 ∧ l=0 ∧ x^2*d^2+p^2=0) ∨
      (f≠0 ∧ x^2*d+s*p=0 ∧ x^2*f+p^2=0 ∧ l = -d ∧ q=s*f ∧ z=d*f ∧ t=p*f)) := by
  intro x
  have nx : x ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero na) nb
  have scale : x^2*b^2 = 4*a^2 := by
    unfold x
    rw [← mul_pow,div_mul_cancel₀ _ nb]
    ring
  have pos : 4*a^2+b^2*s^2 ≠ 0 := by
    rw [← scale,mul_comm (b^2) (s^2),← add_mul]
    exact mul_ne_zero no (pow_ne_zero _ nb)
  obtain ⟨sf,zd,tp,branch,null⟩ := old pos
  by_cases zero : f = 0
  · have norm : x^2*d^2+p^2 = 0 := by
      apply mul_left_injective₀ (pow_ne_zero 2 nb)
      linear_combination null zero + d^2*scale
    have dn : d ≠ 0 := by
      intro dz
      rw [dz,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at norm
      exact pow_ne_zero 2 np norm
    have qz : q = 0 := by rw [← sf,zero,mul_zero]
    rw [qz,zero_add] at clock
    exact ⟨dn,.inl ⟨zero,qz,by rw [zd,zero,mul_zero],by rw [tp,zero,mul_zero],
      (mul_eq_zero.mp clock).resolve_right np,norm⟩⟩
  · have orth : x^2*d+s*p = 0 := by
      apply mul_left_injective₀ (pow_ne_zero 2 nb)
      linear_combination branch.resolve_left zero + d*scale
    have dn : d ≠ 0 := by
      intro dz
      rw [dz,mul_zero,zero_add] at orth
      exact mul_ne_zero ns np orth
    have row : s*q+p^2+x^2*(f+d^2) = 0 := by
      apply mul_left_injective₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 nb))
      linear_combination e1 + 2*(f+d^2)*scale
    rw [← sf] at row clock
    have acc : x^2*f+p^2 = 0 := by
      apply mul_left_injective₀ (show x^2+s^2 ≠ 0 from no)
      linear_combination x^2*row - (x^2*d-s*p)*orth
    have rate : l = -d := by
      apply mul_left_injective₀ (mul_ne_zero (pow_ne_zero 2 nx) np)
      linear_combination x^2*clock - s*acc + p*orth
    exact ⟨dn,.inr ⟨zero,orth,acc,rate,sf.symm,zd,tp⟩⟩

end QSR.Integration.Ord.AxisField.Lower
