import Small0w
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fast0w
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x : ResidueField O}


theorem compactRatio {F : Type} [Field F] [CharZero F] {a b l p q r w x : F}
    (na : a ≠ 0) (sq : w^2= -(a*b)) (r0 : b*(a*p-b*r-q*w)+2*w*x = 0)
    (eq : compact a b l p q r w x = 0) : x=w ∨ 2*x=w := by
  unfold compact at eq
  have u : (x-w)^2*(2*x-w)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (8:F)≠0 by norm_num) na)
    linear_combination eq - 6*a*(x-2*w)*r0 -
      (-3*a*b*l*w+a*b*l*x+3*a*b*q+12*a*p*w-4*a*p*x+16*a*w-12*a*x-6*b*r*w+2*b*r*x)*sq
  rcases mul_eq_zero.mp u with v|v
  · exact Or.inl (sub_eq_zero.mp (pow_eq_zero v))
  · exact Or.inr (sub_eq_zero.mp v)

theorem impossibleRatio {F : Type} [Field F] [CharZero F] {x y w : F} {α : ℚ}
    (nx : x ≠ 0) (pa : 0<α) (qa : α<1) (sy : y=(α:F)*x)
    (eq : y^2-(2*x-w)*y-4*w^2+12*w*x-8*x^2=0) (ratio : x=w ∨ 2*x=w) : False := by
  have a : (α:F) ≠ 0 := Rat.cast_ne_zero.mpr pa.ne'
  have b : (α:F) ≠ 1 := by exact_mod_cast qa.ne
  subst y
  rcases ratio with h|h
  · subst w
    apply mul_ne_zero (mul_ne_zero a (sub_ne_zero.mpr b)) (pow_ne_zero 2 nx)
    linear_combination eq
  · subst w
    apply pow_ne_zero 2 (mul_ne_zero a nx)
    linear_combination eq

theorem smallRatio (r : Remaining) (rows : FieldRows h r) {co : ConstantsIn O}
    (u : Time0u.Base h O co w) (rx : Reduces O (X h) x)
    (sm : Reduces O (torque h/k h) 0) : x=w ∨ 2*x=w := by
  letI : CharZero (ResidueField O) := co.characteristic
  have a : putConstant co (m.a:ℂ)≠0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  obtain ⟨η,e,_,small⟩ := pole_inverse u.out
  have sk : Reduces O (k h)⁻¹ 0 := ⟨η,eq_inv_of_mul_eq_one_left e,small⟩
  have sq := u.sq
  rw [FaceZ.constant,map_mul] at sq
  have er := (Equal0v.stationary r rows u rx sm).even
  simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul,add_zero] at er
  exact compactRatio a sq er (compactSmall r rows u.tng co sk sm u.shear rx)

theorem bounded (r : Remaining) (rows : FieldRows h r) {co : ConstantsIn O}
    (u : Time0u.Base h O co w) (sm : Reduces O (torque h/k h) 0) : torque h ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  by_contra bad
  obtain ⟨x,y,α,rx,_,nx,pa,qa,sy,_,eq⟩ := u.slow r rows bad sm
  exact impossibleRatio nx pa qa sy eq (smallRatio r rows u rx sm)

end QSR.Integration.Ord.AxisField.Lower.Fast0w
