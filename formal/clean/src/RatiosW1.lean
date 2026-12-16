import Assembly131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

variable {O : ValuationSubring K} {ε e x y z t k₀ j₀ a c : K}
variable {E Y κ J α : ResidueField O}

theorem liftW1 (co : ConstantsIn O) {p Z w : K} {P : ResidueField O}
    (nc : κ ≠ 0) (rc : Reduces O w (κ^4)) (rp : Reduces O p (κ^4*P))
    (obs : Reduces O (2*(p+w*Z)) 0) : Reduces O Z (-P) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have n := pow_ne_zero 4 nc
  have h := ((obs.div two two_ne_zero).sub rp).div rc n
  rw [mul_div_cancel_left₀ _ (two.nonzero two_ne_zero),add_sub_cancel_left,
    mul_div_cancel_left₀ _ (rc.nonzero n),zero_div,zero_sub,neg_div,mul_div_cancel_left₀ _ n] at h
  exact h

theorem zW1 (co : ConstantsIn O) (nk : κ ≠ 0) (rk : Reduces O k₀ κ)
    (rc : Reduces O (ε*c) (κ^4)) (ry : Reduces O (ε^2*e^1*y) Y)
    (obs : Reduces O (ε^4*e^2*(2*(k₀^4*y^2+c*z))) 0) :
    Reduces O (ε^3*e^2*z) (-(Y^2)) := by
  apply liftW1 co nk rc ((rk.pow 4).mul (ry.pow 2))
  convert obs using 1
  ring

theorem tW1 (co : ConstantsIn O) (nk : κ ≠ 0) (rk : Reduces O k₀ κ)
    (rc : Reduces O (ε*c) (κ^4)) (ry : Reduces O (ε^2*e^1*y) Y)
    (rz : Reduces O (ε^3*e^2*z) (-(Y^2)))
    (obs : Reduces O (ε^5*e^3*(2*(3*k₀^4*y*z+c*t))) 0) :
    Reduces O (ε^4*e^3*t) (3*Y^3) := by
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have q := (((three.mul (rk.pow 4)).mul ry).mul rz)
  rw [show 3*κ^4*Y* -(Y^2)=κ^4* -(3*Y^3) by ring] at q
  rw [← neg_neg (3*Y^3)]
  apply liftW1 co nk rc q
  convert obs using 1
  ring

theorem algebraW1 {F : Type} [Field F] [CharZero F] {k j e y : F} (nk : k ≠ 0)
    (non : e = 1 ∨ y = 1)
    (h : -5*k^4*e^3-13*k^4*j*e^2*y+4*e*y^2-24*j*y^3=0)
    (g : 4*k^4*e^2*y^2+y*(3*y^3)+(-(y^2))^2=0) : 121*k^4*j^2+81=0 := by
  have eq : 4*y^2*(k^4*e^2+y^2)=0 := by linear_combination g
  rcases mul_eq_zero.mp eq with q|q
  · have a : y = 0 := by
      by_contra ny
      exact (mul_ne_zero (by norm_num : (4:F) ≠ 0) (pow_ne_zero _ ny)) q
    rw [a] at non h
    rw [non.resolve_right zero_ne_one] at h
    simp [nk] at h
  · have ne : e ≠ 0 := by
      intro u
      rw [u] at non q
      rw [non.resolve_left zero_ne_one] at q
      norm_num at q
    have a : k^4*e^2*(11*j*y-9*e)=0 := by linear_combination h + (24*j*y-4*e)*q
    have d := (mul_eq_zero.mp a).resolve_left (mul_ne_zero (pow_ne_zero _ nk) (pow_ne_zero _ ne))
    apply mul_left_cancel₀ (pow_ne_zero 2 ne)
    linear_combination 121*j^2*q - (11*j*y+9*e)*d

theorem finalW1 (co : ConstantsIn O) (rk : Reduces O k₀ κ) (nk : κ ≠ 0)
    (rj : Reduces O j₀ J) (ra : Reduces O a α) (na : α ≠ 0)
    (re : Reduces O e E) (non : E = 1 ∨ Y = 1)
    (one : ε*x = 1) (ry : Reduces O (ε^2*e^1*y) Y)
    (rz : Reduces O (ε^3*e^2*z) (-(Y^2))) (rt : Reduces O (ε^4*e^3*t) (3*Y^3))
    (hh : Reduces O (ε^4*e^3*(6*k₀^2*a*(-5*k₀^4*x^4-13*k₀^4*j₀*x^2*y+4*y^2-8*j₀*t))) 0)
    (gg : Reduces O (ε^6*e^4*(24*k₀^2*(4*k₀^4*x^2*y^2+y*t+z^2))) 0) :
    121*κ^4*J^2+81=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have z4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have z5 : Reduces O 5 5 := by simpa only [map_ofNat] using co.specialize (5:ℂ)
  have z6 : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have z8 : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have z13 : Reduces O 13 13 := by simpa only [map_ofNat] using co.specialize (13:ℂ)
  have z24 : Reduces O 24 24 := by simpa only [map_ofNat] using co.specialize (24:ℂ)
  have h0 := ((z6.mul (rk.pow 2)).mul ra).mul
    (((((z5.neg.mul (rk.pow 4)).mul (re.pow 3)).sub
      ((((z13.mul (rk.pow 4)).mul rj).mul (re.pow 2)).mul ry)).add
      ((z4.mul re).mul (ry.pow 2))).sub ((z8.mul rj).mul rt))
  have g0 := (z24.mul (rk.pow 2)).mul
    (((((z4.mul (rk.pow 4)).mul (re.pow 2)).mul (ry.pow 2)).add (ry.mul rt)).add (rz.pow 2))
  have u := congrArg (fun r : K => r^2) one
  have v := congrArg (fun r : K => r^4) one
  simp only [one_pow,mul_pow] at u v
  apply algebraW1 nk non
  · have h1 := h0.unique (v:=0) (by
      convert hh using 1
      linear_combination 30*k₀^6*a*e^3*v + 78*k₀^6*a*j₀*e^3*ε^2*y*u)
    have nh : 6*κ^2*α ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 nk)) na
    linear_combination (mul_eq_zero.mp h1).resolve_left nh
  · have g1 := g0.unique (v:=0) (by
      convert gg using 1
      linear_combination -96*k₀^6*ε^4*e^4*y^2*u)
    exact (mul_eq_zero.mp g1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 nk))

end QSR.Integration.Ord.AxisField.Lower
