import Diff02jO
import Diff12jO
import Diff22jO
import Elim2jO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
    {h : Ready u m} {O : ValuationSubring K} {η L : K}
    {p t w A J X Y B E : ResidueField O}

theorem kill2j (co : ConstantsIn O) (g : Tangent69 h O η) (nt : t≠0) (np : p ≠ -2)
    (dp : Pair74 h O η 1 p (-2*(p+1)*(p+2))) (dt : Pair74 h O η 1 t ((2-p)*t))
    (dw : Pair74 h O η 1 w 0) (dA : Pair74 h O η 1 A (2*(p-2)*A)) (dJ : Pair74 h O η 1 J 0)
    (dx : Pair74 h O η L X (dx2j p t w A X Y B E)) (dy : Pair74 h O η L Y (dy2j p t w A X Y B E))
    (db : Pair74 h O η L B (-8*X-8*(p+2)*Y-2*(p+1)*B)) (de : Pair74 h O η L E (-p*E))
    (obs : obs2j p t w A J X Y B E=0) : X=0 ∧ Y=0 ∧ B=0 ∧ E=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have pb : p+2≠0 := fun v => np (eq_neg_of_add_eq_zero_left v)
  have u := diff02jO co g dp dt dw dA dJ dx dy db de obs
  have v := diff12jO co g dp dt dw dA dJ dx dy db de u
  have z := diff22jO co g dp dt dw dA dJ dx dy db de v
  refine elim2jO pb nt ?_ ?_ obs u v z
  · by_cases ep : p+1=0
    · rw [eq_neg_of_add_eq_zero_left ep]
      norm_num
    have nq : -2*(p+1)*(p+2)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) ep) pb
    have num := num2g (h:=h) (η:=η) co
    intro bad
    have d0 := (((((dp.times dp).times dp).num 14).add ((dp.times dp).num 241)).add (dp.num 224)).add (negPair74 (num 72))
    simp only [Nat.cast_ofNat] at d0
    have q0 := d0.zero g (by linear_combination bad)
    have s1 : 42*p^2+482*p+224=0 := (mul_eq_zero.mp
      (show (42*p^2+482*p+224)*(-2*(p+1)*(p+2))=0 by linear_combination q0)).resolve_right nq
    have d1 := (((dp.times dp).num 42).add (dp.num 482)).add (num 224)
    simp only [Nat.cast_ofNat] at d1
    have q1 := d1.zero g (by linear_combination s1)
    have s2 : 84*p+482=0 := (mul_eq_zero.mp
      (show (84*p+482)*(-2*(p+1)*(p+2))=0 by linear_combination q1)).resolve_right nq
    have d2 := (dp.num 84).add (num 482)
    simp only [Nat.cast_ofNat] at d2
    have q2 := d2.zero g s2
    rw [add_zero] at q2
    exact mul_ne_zero (by norm_num) nq q2
  · by_cases ep : p+1=0
    · rw [eq_neg_of_add_eq_zero_left ep]
      norm_num
    have nq : -2*(p+1)*(p+2)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) ep) pb
    have num := num2g (h:=h) (η:=η) co
    intro bad
    have d1 := (((dp.times dp).num 14).add (dp.num 71)).add (num 80)
    simp only [Nat.cast_ofNat] at d1
    have q1 := d1.zero g (by linear_combination bad)
    have s2 : 28*p+71=0 := (mul_eq_zero.mp
      (show (28*p+71)*(-2*(p+1)*(p+2))=0 by linear_combination q1)).resolve_right nq
    have d2 := (dp.num 28).add (num 71)
    simp only [Nat.cast_ofNat] at d2
    have q2 := d2.zero g s2
    rw [add_zero] at q2
    exact mul_ne_zero (by norm_num) nq q2

end QSR.Integration.Ord.AxisField.Lower
