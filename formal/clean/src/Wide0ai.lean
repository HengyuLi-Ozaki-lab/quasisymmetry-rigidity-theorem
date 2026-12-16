import Balance0ai
import FormW0ai

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 230000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t z : K} {n : ℕ} {ι ξ T J d v C D : ResidueField O}
open EndW0r Time0s Time0t

theorem wide_algebra {F : Type} [Field F] [CharZero F] {a b l w p q r J d v C i : F}
    (na : a≠0) (ni : i≠0)
    (eq : C=v*(J-v)/(2*a))
    (wa : formAW (grid a b l w p q r 0 0 J d v C (2*J) i)=0)
    (wb : formBW (grid a b l w p q r 0 0 J d v C (2*J) i)=0) :
    v=0 ∨ v=J := by
  rw [atAW] at wa
  rw [atBW] at wb
  by_contra out
  obtain ⟨nv,ne⟩ := not_or.mp out
  have nc : C≠0 := by
    rw [eq]
    exact div_ne_zero (mul_ne_zero nv (sub_ne_zero.mpr (Ne.symm ne))) (mul_ne_zero two_ne_zero na)
  have T : 16*C*a^3*i*(v-6*J)=0 := by linear_combination wa
  have zz := (mul_eq_zero.mp T).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nc) (pow_ne_zero 3 na)) ni)
  have eqv := sub_eq_zero.mp zz
  subst v
  have nj : J≠0 := by intro z;apply nv;rw [z,mul_zero]
  have pivot := (eq_div_iff (mul_ne_zero two_ne_zero na)).mp eq
  have h0 : 100224*C*a^3*i*J^3=0 := by
    linear_combination wb-20160*C*a^3*i*J*pivot
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nc)
    (pow_ne_zero 3 na)) ni) (pow_ne_zero 3 nj) h0

theorem Locus.first (r : Remaining) (rows : FieldRows h r)
    (g : Locus h O e i ι 0 J d v) : v=0 ∨ v=J := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have s := g.wide g.balance
  have x := sourceAW r rows s
  have y := sourceBW r rows s
  unfold values at x y
  exact wide_algebra g.na g.ni rfl x y

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
