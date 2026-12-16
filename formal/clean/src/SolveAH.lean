import MotionAH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShiftedAH
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


theorem solve {y z u v p q n : K} {Y Z U V k : ResidueField O}
    (co : ConstantsIn O)
    (ry : Reduces O (y/η) Y) (rz : Reduces O (z/η) Z)
    (rn : Reduces O n k) (rp : Reduces O p (-2)) (rq : Reduces O q 0)
    (r1 : Reduces O ((2*u-z-(n+4)*y)/η) (2*U-Z-(k+4)*Y))
    (r2 : Reduces O ((-6*v+(12*(q+2*p^2)+78*p-122)*y +
      (6*p+52)*(z+(n-p+2)*y-2*u) + (6*n+56)*u)/η)
      (-6*V-182*Y+40*(Z+(k+4)*Y-2*U)+(6*k+56)*U)) :
    Reduces O (u/η) U ∧ Reduces O (v/η) V := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have six : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have uc := (r1.add ((rn.add four).mul ry)).add rz
  rw [←mul_div_assoc,←add_div,sub_add_cancel,←add_div,sub_add_cancel,sub_add_cancel,sub_add_cancel] at uc
  have ru := unscale two (by norm_num) uc
  have h12 : Reduces O 12 12 := by simpa only [map_ofNat] using co.specialize (12:ℂ)
  have h78 : Reduces O 78 78 := by simpa only [map_ofNat] using co.specialize (78:ℂ)
  have h122 : Reduces O 122 122 := by simpa only [map_ofNat] using co.specialize (122:ℂ)
  have h52 : Reduces O 52 52 := by simpa only [map_ofNat] using co.specialize (52:ℂ)
  have h56 : Reduces O 56 56 := by simpa only [map_ofNat] using co.specialize (56:ℂ)
  have h3 := ((h12.mul (rq.add (two.mul (rp.pow 2)))).add (h78.mul rp)).sub h122
  have h4 := (six.mul rp).add h52
  have h5 := (six.mul rn).add h56
  have h6 := (rn.sub rp).add two
  have gg := ((r2.sub (h5.mul ru)).sub (h4.mul ((rz.add (h6.mul ry)).sub
    (two.mul ru)))).sub (h3.mul ry)
  refine ⟨ru,unscale six.neg (by norm_num) ?_⟩
  convert gg using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower.ShiftedAH
