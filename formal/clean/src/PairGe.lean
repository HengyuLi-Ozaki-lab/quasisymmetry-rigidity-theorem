import CenterGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000

theorem resultant {d E : ℂ}
    (M₁ : 12*E^2+(16*d^2-40*d+30)*E+d^2-d=0)
    (M₂ : (32*d^2-160*d+140)*E^2+(48*d^2-196*d+142)*E+d^2+3*d-16=0) :
    2304*(d-4)^2*(d-2)*(2*d-3)^2*(5*d-3)*(4*d^2-8*d+7)=0 := by
  let L := -16*(d-4)*(32*d^3-112*d^2+116*d-39)
  let T := -16*(d-4)*(2*d^3-4*d^2+2*d-3)
  have m : L*E+T=0 := by
    unfold L T
    linear_combination 12*M₂-(32*d^2-160*d+140)*M₁
  linear_combination (norm := ring1) (12*E*L+(16*d^2-40*d+30)*L-12*T)*m-L^2*M₁

theorem pair {a b c d v z : ℂ}
    (r : a*v+b*z=0) (s : c*v+d*z=0) (n : v≠0 ∨ z≠0) : a*d-b*c=0 := by
  rcases n with n|n
  · apply mul_right_cancel₀ n
    linear_combination d*r-b*s
  · apply mul_right_cancel₀ n
    linear_combination a*s-c*r

theorem halfSlope {d t a w U V : ℂ} (na : a≠0) (nw : w≠0) (nt : t≠0)
    (q : ℚ) (qd : d=(q:ℂ)) (hd : 2*q≤1)
    (R : -4*a*w*(4*t^2+1)*(d-3)*U + 8*a*t*w^2*(d-3)*(2*d-3)*V=0)
    (H : 4*a^2*(t*w*(8*t^2*d+2*t^2-d+5)*U - w^2*d*(8*t^2*d-10*t^2+d-1)*V)=0)
    (J : 24*a^2*w*(16*(t^2)^2*d-388*(t^2)^2+22*t^2*d-150*t^2+1)*U+
       48*a^2*t*w^2*(166*t^2*d-256*t^2+d^2+d-13)*V=0)
    (n : U≠0 ∨ V≠0) : False := by
  have z : d-3≠0 := by rw [qd];exact_mod_cast (by linarith : q-3≠0)
  have H' : t*w*(8*t^2*d+2*t^2-d+5)*U+(-(w^2*d*(8*t^2*d-10*t^2+d-1)))*V=0 := by
    rw [neg_mul,←sub_eq_add_neg]
    exact (mul_eq_zero.mp H).resolve_left (by exact mul_ne_zero (by norm_num) (pow_ne_zero _ na))
  have x := pair R H' n
  have y := pair R J n
  have m₁ : 12*(t^2)^2+(16*d^2-40*d+30)*t^2+d^2-d=0 := by
    apply mul_left_cancel₀ (show 4*a*w^3*(d-3)≠0 from mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) na) (pow_ne_zero _ nw)) z)
    linear_combination x
  have m₂ : (32*d^2-160*d+140)*(t^2)^2+(48*d^2-196*d+142)*t^2+d^2+3*d-16=0 := by
    have a3 := pow_ne_zero 3 na
    have w3 := pow_ne_zero 3 nw
    have h : -192*a^3*t*w^3*(d-3)≠0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) a3) nt) w3) z
    apply mul_left_cancel₀ h
    linear_combination y
  have f := resultant m₁ m₂
  rw [qd] at f
  have g : 2304*(q-4)^2*(q-2)*(2*q-3)^2*(5*q-3)*(4*q^2-8*q+7)=0 := by exact_mod_cast f
  have p : 4*q^2-8*q+7>0 := by nlinarith [sq_nonneg (q-1)]
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 2≠0)] at g
  rcases g with (((((g|g)|g)|g)|g)|g) <;> linarith

end QSR.Integration.Ord.AxisField.Lower.FastGe
