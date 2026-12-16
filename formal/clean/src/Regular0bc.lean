import FirstH0bc
import PhysicalR0bc
import PhysicalH0bc
import Shear0bc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Slow0bc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
variable {s : K} {σ : ℕ→K}

open Scale0at (Known deriv)
variable {co : ConstantsIn O} {w x t A P T q : ResidueField O}
variable {j : ℕ} {z : K}
open Taylor0av (labels)

theorem sqLabel (r : Remaining) (c : Site h O co w x t) :
    w^2= -(labels m r co 2 * labels m r co 3) := by
  have e := c.sq
  rw [FaceZ.constant,map_mul] at e
  exact e

theorem naLabel (m : Mark Ω B Ψ) (r : Remaining) (co : ConstantsIn O) :
    labels m r co 2≠0 :=
  (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)

theorem nbLabel (m : Mark Ω B Ψ) (r : Remaining) (co : ConstantsIn O) :
    labels m r co 3≠0 :=
  (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne'))

theorem noBad (r : Remaining) (rows : FieldRows h r) (c : Site h O co w x t)
    (p : Probe (intrinsic h) O (time h) (deriv (time h)) j z q)
    (pw : Marked (intrinsic h) O (deriv (time h)) j z (W h) w A)
    (px : Marked (intrinsic h) O (deriv (time h)) j z (X h) x P)
    (pt : Marked (intrinsic h) O (deriv (time h)) j z (torque h) t T) :
    A=0 ∧ P=0 ∧ T=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let σ := pull (symbolW0q h r)
  have g := markAll r c p ⟨_,_,pw⟩ px ⟨_,_,pt⟩
  have e := leadW c p pw px pt
  subst A
  have pm : Marked (intrinsic h) O (deriv (time h)) j z (σ 0) 0 0 := p.param
  have lr : ∀ i, 2 ≤ i → i ≤ 16 →
      Marked (intrinsic h) O (deriv (time h)) j z (σ i) (labels m r co i) 0 := by
    intro i lo hi
    dsimp only [σ]
    rw [constEntry r i lo hi]
    exact p.val _
  have na := naLabel m r co
  have dx := move c p px px
  obtain ⟨c0,e⟩ := leadingR p g pm (physicalR r rows) lr pw px dx
  have n3 : q≠3 := by simpa only [Nat.cast_ofNat] using p.gap 3
  have ex : P=0 := (mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) na) c.nw) (sub_ne_zero.mpr n3))
  subst P
  simp only [mul_zero] at dx
  have dt := move c p px pt
  have d2 := move c p px dt
  have y := leadingH p g pm (physicalH r rows) lr pw px dx pt dt d2 (sqLabel r c) c.hx c0
  have et : T=0 := (mul_eq_zero.mp y).resolve_left (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ na)) (pow_ne_zero _ c.nw))
    (pow_ne_zero _ (nonzeroIW1i p.good)))
  exact ⟨rfl,rfl,et⟩

theorem regular (r : Remaining) (rows : FieldRows h r) (c : Site h O co w x t) :
    Regular O (deriv (time h)) (W h) ∧ Regular O (deriv (time h)) (X h) ∧
      Regular O (deriv (time h)) (torque h) := by
  let u : Fin 3 → K := ![W h,X h,torque h]
  let v : Fin 3 → ResidueField O := ![w,x,t]
  have mu : ∀ i, u i∈intrinsic h := by
    intro i
    fin_cases i
    · exact Bound0y.w_mem h
    · exact Bound0y.x_mem h
    · exact torsion_mem h
  have ru : ∀ i, Reduces O (u i) (v i) := by
    intro i
    fin_cases i
    · exact c.shear
    · exact c.rx
    · exact c.rt
  have reg : ∀ i, Regular O (deriv (time h)) (u i) := by
    apply Normal0as.regular c.toClock mu ru
    intro j z q p b g
    obtain ⟨v0,v1,v2⟩ := noBad r rows c p (g 0) (g 1) (g 2)
    intro i
    fin_cases i
    · exact v0
    · exact v1
    · exact v2
  exact ⟨reg 0,reg 1,reg 2⟩

end QSR.Integration.Ord.AxisField.Lower.Slow0bc
