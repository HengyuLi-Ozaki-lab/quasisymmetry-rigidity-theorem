import RatiosW1b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
variable {O : ValuationSubring K} {ε e x y z t k₀ j₀ a b c : K}
variable {E Y κ J α β : ResidueField O}
theorem finalW1b (co : ConstantsIn O) (rk : Reduces O k₀ κ) (nk : κ ≠ 0)
    (rj : Reduces O j₀ J) (ra : Reduces O a α) (na : α ≠ 0) (rb : Reduces O b β)
    (re : Reduces O e E) (non : E = 1 ∨ Y = 1)
    (rx : Reduces O (ε*x) κ) (ry : Reduces O (ε^2*e^1*y) (κ*Y))
    (rz : Reduces O (ε^3*e^2*z) (κ*ZW1b E Y)) (rt : Reduces O (ε^4*e^3*t) (κ*TW1b E Y))
    (hh : Reduces O (ε^4*e^3*(6*((b+a*j₀^2)*k₀^4*(-k₀^3*t+k₀^2*y^2+32*k₀*x^2*y-16*x^4)+a*(k₀^3*t+k₀^2*y^2-41*k₀*x^2*y+65*x^4)))) 0)
    (gg : Reduces O (ε^6*e^4*(24*a*k₀^4*t*y+24*a*k₀^4*z^2-264*a*k₀^3*x*y*z+192*a*k₀^2*x^2*y^2+1032*a*k₀*x^4*y-1200*a*x^6)) 0) :
    ∃ v : ResidueField O, 4*v^4-17*v^3+27*v^2+3*v-25=0 ∧
      (3*v^3-15*v^2+5*v-9)*κ^4*(β+α*J^2)+α*(-3*v^3+13*v^2+4*v-40)=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have n6 : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have n16 : Reduces O 16 16 := by simpa only [map_ofNat] using co.specialize (16:ℂ)
  have n32 : Reduces O 32 32 := by simpa only [map_ofNat] using co.specialize (32:ℂ)
  have n41 : Reduces O 41 41 := by simpa only [map_ofNat] using co.specialize (41:ℂ)
  have n65 : Reduces O 65 65 := by simpa only [map_ofNat] using co.specialize (65:ℂ)
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using co.specialize (24:ℂ)
  have n264 : Reduces O 264 264 := by simpa only [map_ofNat] using co.specialize (264:ℂ)
  have n192 : Reduces O 192 192 := by simpa only [map_ofNat] using co.specialize (192:ℂ)
  have n1032 : Reduces O 1032 1032 := by simpa only [map_ofNat] using co.specialize (1032:ℂ)
  have n1200 : Reduces O 1200 1200 := by simpa only [map_ofNat] using co.specialize (1200:ℂ)
  have d := ((rk.pow 2).mul (ry.pow 2)).mul re
  have u := (((rk.mul (rx.pow 2)).mul ry).mul (re.pow 2))
  have v := (rx.pow 4).mul (re.pow 3)
  have h0 := n6.mul ((((rb.add (ra.mul (rj.pow 2))).mul (rk.pow 4)).mul
    (((((rk.pow 3).neg.mul rt).add d).add (n32.mul u)).sub (n16.mul v))).add
    (ra.mul (((((rk.pow 3).mul rt).add d).sub (n41.mul u)).add (n65.mul v))))
  have h1 := h0.unique (v:=0) (by convert hh using 1; ring)
  have g0 := ((((((n24.mul ra).mul (rk.pow 4)).mul ((rt.mul ry).add (rz.pow 2))).sub
    (((((((n264.mul ra).mul (rk.pow 3)).mul rx).mul ry).mul rz).mul re))).add
    (((((n192.mul ra).mul (rk.pow 2)).mul (rx.pow 2)).mul (ry.pow 2)).mul (re.pow 2))).add
    (((((n1032.mul ra).mul rk).mul (rx.pow 4)).mul ry).mul (re.pow 3))).sub
    (((n1200.mul ra).mul (rx.pow 6)).mul (re.pow 4))
  have g1 := g0.unique (v:=0) (by convert gg using 1; ring)
  unfold TW1b ZW1b at h1 g1
  have g2 : 4*Y^4-17*Y^3*E+27*Y^2*E^2+3*Y*E^3-25*E^4=0 := by
    apply mul_left_cancel₀ (show 24*α*κ^6 ≠ 0 by exact mul_ne_zero (mul_ne_zero (by norm_num) na) (pow_ne_zero _ nk))
    linear_combination g1
  have ne : E ≠ 0 := by
    intro ez
    rw [ez] at non g2
    rw [non.resolve_left zero_ne_one] at g2
    norm_num at g2
  have d : ∀ v : ResidueField O, Y = v*E →
       4*v^4-17*v^3+27*v^2+3*v-25=0 ∧
      (3*v^3-15*v^2+5*v-9)*κ^4*(β+α*J^2)+α*(-3*v^3+13*v^2+4*v-40)=0 := by
    intro w eq
    rw [eq] at g2 h1
    constructor
    · apply mul_left_cancel₀ (pow_ne_zero 4 ne)
      linear_combination g2
    · apply mul_left_cancel₀ (show -6*κ^4*E^3 ≠ 0 by
        exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nk)) (pow_ne_zero _ ne))
      linear_combination h1
  exact ⟨Y/E,d _ (div_mul_cancel₀ _ ne).symm⟩

end QSR.Integration.Ord.AxisField.Lower
