import ReadR0at
import ReadH0at
import Slots0at
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Scale0at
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

variable {j : ℕ} {z : K} {q A P T w t : ResidueField O}

theorem indicial (r : Remaining) (rows : FieldRows h r) (c : Scene h O s w t)
    (p : Probe (intrinsic h) O s (deriv s) j z q)
    (v : Marked (intrinsic h) O (deriv s) j z (δ s) 1 A)
    (hw : Marked (intrinsic h) O (deriv s) j z (W h) w P)
    (ht : Marked (intrinsic h) O (deriv s) j z (torque h) t T) : A=0 ∧ T=0 := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  let σ := grid (symbolW0q h r) s
  have g := grid_all r c p v ⟨_,_,hw⟩ ⟨_,_,ht⟩
  have pm : Marked (intrinsic h) O (deriv s) j z (σ 0) 0 0 := by
    dsimp only [σ]; rw [grid0];exact p.param
  have ar : Marked (intrinsic h) O (deriv s) j z (σ 2) (putConstant p.co (m.a:ℂ)) 0 := by
    dsimp only [σ];rw [grid_le (by decide) (by decide)];exact p.val _
  have lr : Marked (intrinsic h) O (deriv s) j z (σ 4) (putConstant p.co (m.lam:ℂ)) 0 := by
    dsimp only [σ];rw [grid_le (by decide) (by decide)];exact p.val _
  have rr : Marked (intrinsic h) O (deriv s) j z (σ 8) (putConstant p.co (r.p₂ 2:ℂ)) 0 := by
    dsimp only [σ];rw [grid_le (by decide) (by decide)];exact p.val _
  have x0 : Marked (intrinsic h) O (deriv s) j z (s^1*X h) (-1) (-A) := by
    rw [pow_one,← neg_eq_iff_eq_neg.mpr c.rate];exact v.neg
  have x1 := shift p v 1 x0
  have x2 := shift p v 2 x1
  have x3 := shift p v 3 x2
  have n0 : putConstant p.co (m.a:ℂ)≠0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have n1 : q-1 ≠0 := sub_ne_zero.mpr (by simpa only [Nat.cast_one] using p.gap 1)
  have n2 : q-2 ≠0 := sub_ne_zero.mpr (by simpa only [Nat.cast_ofNat] using p.gap 2)
  have n3 : q-3 ≠0 := sub_ne_zero.mpr (by simpa only [Nat.cast_ofNat] using p.gap 3)
  have u : 256*putConstant p.co (m.a:ℂ)*(q-1)*(q-2)*A=0 := by
    refine highR p g pm (realR r rows c.eq) ar ?_ ?_ ?_
    · rw [grid_x r s 0 (by decide)];exact x0
    · rw [grid_x r s 1 (by decide)];convert x1 using 1 <;> push_cast <;> ring
    · rw [grid_x r s 2 (by decide)];convert x2 using 1 <;> push_cast <;> ring
  have U := (mul_eq_zero.mp u).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) n0) n1) n2)
  subst A
  have t0 : Marked (intrinsic h) O (deriv s) j z (s^0*torque h) t T := by
    rw [pow_zero,one_mul];exact ht
  have t1 := shift p v 0 t0
  have t2 := shift p v 1 t1
  have t3 := shift p v 2 t2
  have u : 1536*(putConstant p.co (m.a:ℂ))^2*q*(q-2)*(q-3)*T=0 := by
    refine highH (t:=t) p g pm (realH r rows c.eq) ar lr rr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [grid_x r s 0 (by decide)];convert x0 using 1;ring
    · rw [grid_x r s 1 (by decide)];convert x1 using 1 <;> push_cast <;> ring
    · rw [grid_x r s 2 (by decide)];convert x2 using 1 <;> push_cast <;> ring
    · rw [grid_x r s 3 (by decide)];convert x3 using 1 <;> push_cast <;> ring
    · rw [grid_t r s 0 (by decide)];exact t0
    · rw [grid_t r s 1 (by decide)];convert t1 using 1 <;> push_cast <;> ring
    · rw [grid_t r s 2 (by decide)];convert t2 using 1 <;> push_cast <;> ring
    · rw [grid_t r s 3 (by decide)];convert t3 using 1 <;> push_cast <;> ring
  exact ⟨rfl,(mul_eq_zero.mp u).resolve_left (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ n0)) (nonzeroIW1i p.good)) n2) n3)⟩

end QSR.Integration.Ord.AxisField.Lower.Scale0at
