import Data2k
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

structure Correct2k (h : Ready u m) (O : ValuationSubring K) (η L : K)
    (p t w A J X Y B E : ResidueField O) : Prop where
  x : 4*X=(p-2)*(B-4*Y) + E*(-4*A*(p-2)^2*(p+2)+20*p*w-2*t)
  y : 8*(p+2)*Y=4*(p+1)*(B-4*Y) + E*(-16*A*(p^3-p^2-12*p-12)-8*J*p*(p+2)
      -20*p*(p+1)*w-(3*p+2)*t)
  d : Pair74 h O η L (B-4*Y) (-2*p*(B-4*Y)+E*(4*A*(p^3-8*p^2-12*p+16)-10*p*w+2*t))
  dx : Pair74 h O η L X (dx2k p t w A X Y B E)
  dy : Pair74 h O η L Y (dy2k p t w A X Y B E)
  db : Pair74 h O η L B (-4*X-4*(p+2)*Y-p*B)
  de : Pair74 h O η L E (-p*E)

theorem solve2k (co : ConstantsIn O) (g : Tangent69 h O η) (np : p≠ -2)
    (dp : Pair74 h O η 1 p (-p*(p+2)))
    (dx : Pair74 h O η L X (dx2k p t w A X Y B E)) (dy : Pair74 h O η L Y (dy2k p t w A X Y B E))
    (db : Pair74 h O η L B (-4*X-4*(p+2)*Y-p*B)) (de : Pair74 h O η L E (-p*E))
    (r : obs2k p t w A J X Y B E=0) (s : rOne2k p t w A J X Y B E=0) :
    Correct2k h O η L p t w A J X Y B E := by
  letI : CharZero (ResidueField O) := co.characteristic
  have a : p+2≠0 := fun z => np (eq_neg_of_add_eq_zero_left z)
  have b : p+8≠0 := by
    intro z
    have d := dp.add (num2g (h:=h) (η:=η) co 8)
    simp only [Nat.cast_ofNat] at d
    have bad := d.zero g z
    rw [eq_neg_of_add_eq_zero_left z] at bad
    norm_num at bad
  have nz : 2304*(p+2)^3*(p+8)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 a)) b
  unfold obs2k at r
  unfold rOne2k at s
  refine ⟨?_,?_,?_,dx,dy,db,de⟩
  · apply mul_left_cancel₀ nz
    linear_combination 4*(-192*(p+2)*(p^2-2*p-2))*r-4*(48*(p-4)*(p+2))*s
  · apply mul_left_cancel₀ nz
    linear_combination 8*(p+2)*(-96*(p+5))*s-8*(p+2)*(48*(7*p^2+40*p+28))*r
  · have d := db.add (negPair74 (dy.num 4))
    simp only [Nat.cast_ofNat] at d
    unfold dy2k at d
    convert d using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
