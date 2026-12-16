import Assembly77
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] [CharZero F]
omit [CharZero F] in
theorem square79 {x y d p f q : F}
    (e : x*f+y*q+d^2+p^2=0)
    (gr : 4*(x*d+y*p)*(d*f+p*q)=(y*f-x*q)^2) :
    ((x^2+y^2)*(y*f-x*q)-2*(x*d+y*p)*(y*d-x*p))^2 =
      -4*(x*d+y*p)^4 := by
  let A := x^2+y^2
  let L := x*d+y*p
  let C := y*d-x*p
  let H := y*f-x*q
  let B := d^2+p^2
  let R := d*f+p*q
  have ab : A*B=L^2+C^2 := by unfold A B L C;ring
  have ar : A*R+L*B=C*H := by
    unfold A R L B C H
    linear_combination (x*d+y*p)*e
  change 4*L*R=H^2 at gr
  change (A*H-2*L*C)^2 = -4*L^4
  linear_combination -A^2*gr + 4*A*L*ar - 4*L^2*ab

theorem pair_equation79 {x y d p f q i : F}
    (ni : i^2 = -1)
    (e : (x^2+y^2)*(y*f-x*q)-2*(x*d+y*p)*(y*d-x*p) = 2*(x*d+y*p)^2*i)
    (nl : x*d+y*p ≠ 0) (na : x^2+y^2 ≠ 0) :
    x+i*y ≠ 0 ∧ d+i*p = (-i*(y*f-x*q)/(2*(x*d+y*p)))*(x+i*y) := by
  have a : (x+i*y)*(x-i*y) = x^2+y^2 := by linear_combination -y^2*ni
  have nz : (x+i*y)*(x-i*y) ≠ 0 := a.symm ▸ na
  refine ⟨left_ne_zero_of_mul nz,?_⟩
  apply mul_left_injective₀ (right_ne_zero_of_mul nz)
  dsimp only
  rw [mul_assoc (-i*(y*f-x*q)/(2*(x*d+y*p))),a,div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero (by norm_num) nl)]
  linear_combination i*e+2*(x*d+y*p)*x*d*ni

end QSR.Integration.Ord.AxisField.Lower
