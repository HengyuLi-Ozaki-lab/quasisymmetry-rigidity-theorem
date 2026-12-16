import AssemblyW1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
variable {O : ValuationSubring K} {ε e x y z t k₀ j₀ a b c : K}
variable {E Y κ J α β : ResidueField O}

private theorem liftW1b (co : ConstantsIn O) {p Z w : K} {P : ResidueField O}
    (n : ℕ) (nc : κ ≠ 0) (rc : Reduces O w (κ^n)) (rp : Reduces O p (κ^(n+1)*P))
    (obs : Reduces O (8*(p+w*Z)) 0) : Reduces O Z (κ*(-P)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have eight : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have nn := pow_ne_zero n nc
  have ne : (8:ResidueField O) ≠ 0 := by norm_num
  have h := ((obs.div eight ne).sub rp).div rc nn
  rw [mul_div_cancel_left₀ _ (eight.nonzero ne),add_sub_cancel_left,
    mul_div_cancel_left₀ _ (rc.nonzero nn),zero_div,zero_sub,neg_div,pow_succ,mul_assoc,
    mul_div_cancel_left₀ _ nn,← mul_neg] at h
  exact h

noncomputable def ZW1b {F : Type} [Field F] (E Y : F) := -(5*E^2-7*E*Y+Y^2)
noncomputable def TW1b {F : Type} [Field F] (E Y : F) :=
  -(-20*E^3+41*E^2*Y-16*E*Y^2-9*E*ZW1b E Y+3*Y*ZW1b E Y)

theorem zW1b (co : ConstantsIn O) (nk : κ ≠ 0) (rk : Reduces O k₀ κ)
    (rx : Reduces O (ε*x) κ) (re : Reduces O e E)
    (rc : Reduces O (ε*c) κ) (ry : Reduces O (ε^2*e^1*y) (κ*Y))
    (obs : Reduces O (ε^4*e^2*(8*(5*x^4-7*k₀*x^2*y+k₀^2*(y^2+c*z)))) 0) :
    Reduces O (ε^3*e^2*z) (κ*ZW1b E Y) := by
  have n5 : Reduces O 5 5 := by simpa only [map_ofNat] using co.specialize (5:ℂ)
  have n7 : Reduces O 7 7 := by simpa only [map_ofNat] using co.specialize (7:ℂ)
  have rp := (((n5.mul (rx.pow 4)).mul (re.pow 2)).sub
    ((((n7.mul rk).mul (rx.pow 2)).mul ry).mul re)).add ((rk.pow 2).mul (ry.pow 2))
  rw [show 5*κ^4*E^2-7*κ*κ^2*(κ*Y)*E+κ^2*(κ*Y)^2=κ^(3+1)*(5*E^2-7*E*Y+Y^2) by ring] at rp
  apply liftW1b co 3 nk (w:=k₀^2*(ε*c)) _ rp
  · convert obs using 1; ring
  · convert (rk.pow 2).mul rc using 1; ring

theorem tW1b (co : ConstantsIn O) (nk : κ ≠ 0) (rk : Reduces O k₀ κ)
    (rx : Reduces O (ε*x) κ) (re : Reduces O e E)
    (rc : Reduces O (ε*c) κ) (ry : Reduces O (ε^2*e^1*y) (κ*Y))
    (rz : Reduces O (ε^3*e^2*z) (κ*ZW1b E Y))
    (obs : Reduces O (ε^5*e^3*(8*(-20*x^5+41*k₀*x^3*y-16*k₀^2*x*y^2-9*k₀^2*x^2*z+3*k₀^3*y*z+k₀^3*c*t))) 0) :
    Reduces O (ε^4*e^3*t) (κ*TW1b E Y) := by
  have n20 : Reduces O 20 20 := by simpa only [map_ofNat] using co.specialize (20:ℂ)
  have n41 : Reduces O 41 41 := by simpa only [map_ofNat] using co.specialize (41:ℂ)
  have n16 : Reduces O 16 16 := by simpa only [map_ofNat] using co.specialize (16:ℂ)
  have n9 : Reduces O 9 9 := by simpa only [map_ofNat] using co.specialize (9:ℂ)
  have n3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have rp := (((((n20.neg.mul (rx.pow 5)).mul (re.pow 3)).add
    ((((n41.mul rk).mul (rx.pow 3)).mul ry).mul (re.pow 2))).sub
      ((((n16.mul (rk.pow 2)).mul rx).mul (ry.pow 2)).mul re)).sub
      ((((n9.mul (rk.pow 2)).mul (rx.pow 2)).mul rz).mul re)).add
      (((n3.mul (rk.pow 3)).mul ry).mul rz)
  let Z := ZW1b E Y
  rw [show -20*κ^5*E^3+41*κ*κ^3*(κ*Y)*E^2-16*κ^2*κ*(κ*Y)^2*E-9*κ^2*κ^2*(κ*Z)*E+3*κ^3*(κ*Y)*(κ*Z)
    = κ^(4+1)*(-20*E^3+41*E^2*Y-16*E*Y^2-9*E*Z+3*Y*Z) by ring] at rp
  apply liftW1b co 4 nk (w:=k₀^3*(ε*c)) _ rp
  · convert obs using 1; ring
  · convert (rk.pow 3).mul rc using 1; ring

end QSR.Integration.Ord.AxisField.Lower
