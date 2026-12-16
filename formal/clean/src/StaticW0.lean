import BaseW0
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

/-- Constant-residue equations at a regular curvature pole cannot support
a nonzero residue of U. All unknowns are over the same residue field. -/
theorem staticW0 {F : Type} [Field F] [CharZero F] {c w v x : F}
    (ric : c + 2*v + w^2 = 0) (a : A68 c w v x (2*x) 0 0 0 = 0)
    (r : R68 c w v x (2*x) 0 0 0 = 0) (g : G68 c w v x (2*x) 0 0 0 = 0) :
    v = 0 := by
  unfold A68 at a
  unfold R68 at r
  have eq : c = -2*v-w^2 := by linear_combination ric
  subst c
  have quad : w^2-4*w*x+16*x^2=0 := by linear_combination a - r
  have val : v = (26*w*x-4*w^2)/8 := by linear_combination a / 8
  subst v
  have z : x = 0 := by
    by_contra nx
    have det : (581*x-569*w)*x^5=0 := by
      unfold G68 at g
      linear_combination (8*g - (-24*w^4-1280*w^3*x+7908*w^2*x^2+
        48261*w*x^3-62748*x^4)*quad) / 1728
    have p := (mul_eq_zero.mp det).resolve_right (pow_ne_zero 5 nx)
    have ew : w=581*x/569 := by linear_combination -p/569
    rw [ew] at quad
    have absurd : x^2=0 := by linear_combination (323761/4195381)*quad
    exact pow_ne_zero 2 nx absurd
  subst x
  simp only [mul_zero,zero_pow (by decide : 2≠0),sub_zero,add_zero] at quad
  rw [quad]
  ring

end QSR.Integration.Ord.AxisField.Lower
