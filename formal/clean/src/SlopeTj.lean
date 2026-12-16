import PairGe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FractionTj
open FastGe
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

def Allowed (d t w U V : ℂ) :=
  (d=3/5 ∧ t^2= -1 ∧ ∃ A:ℂ, A≠0 ∧ U=w*A ∧ V= -5*t*A/6) ∨
  (d=3/2 ∧ t^2= -1/4 ∧ ∃ A:ℂ, A≠0 ∧ U=w*A ∧ V= -2*t*A)
theorem slope {d t a w U V : ℂ} (na : a≠0) (nw : w≠0) (nt : t≠0)
    (q : ℚ) (qd : d=(q:ℂ)) (hd : q<2)
    (R : -4*a*w*(4*t^2+1)*(d-3)*U + 8*a*t*w^2*(d-3)*(2*d-3)*V=0)
    (H : 4*a^2*(t*w*(8*t^2*d+2*t^2-d+5)*U - w^2*d*(8*t^2*d-10*t^2+d-1)*V)=0)
    (J : 24*a^2*w*(16*(t^2)^2*d-388*(t^2)^2+22*t^2*d-150*t^2+1)*U+
       48*a^2*t*w^2*(166*t^2*d-256*t^2+d^2+d-13)*V=0)
    (n : U≠0 ∨ V≠0) : Allowed d t w U V := by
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
  have e : d=3/5 ∨ d=3/2 := by
    rw [qd]
    have e' : q=3/5 ∨ q=3/2 := by
      rcases g with (((((g|g)|g)|g)|g)|g) <;> first | left; linarith | right; linarith
    rcases e' with e|e
    · left;rw [e];norm_num
    · right;rw [e];norm_num
  let A := U/w
  have u : U=w*A := (mul_div_cancel₀ _ nw).symm
  rcases e with e|e
  · have tt : t^2= -1 := by
      rw [e] at m₁ m₂
      apply mul_left_cancel₀ (show (-7956/625:ℂ)≠0 by norm_num)
      linear_combination m₂-(347/75)*m₁
    rw [e,tt,u] at R
    have z₁ : 5*A-6*t*V=0 := by
      apply mul_left_cancel₀ (show (-144/25:ℂ)*a*w^2≠0 from
        mul_ne_zero (mul_ne_zero (by norm_num) na) (pow_ne_zero _ nw))
      linear_combination R
    have v : V= -5*t*A/6 := by linear_combination t/6*z₁+V*tt
    refine .inl ⟨e,tt,A,?_,u,v⟩
    intro h
    rw [h,mul_zero] at u v
    rcases n with n|n
    · exact n u
    · exact n (by simpa only [zero_div] using v)
  · have tt : t^2= -1/4 := by
      rw [e] at m₁
      apply sub_eq_zero.mp
      apply (sq_eq_zero_iff).mp
      linear_combination m₁/12
    rw [e,tt,u] at J
    have z₁ : A-2*t*V=0 := by
      apply mul_left_cancel₀ (show (180:ℂ)*a^2*w^2≠0 from
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ na)) (pow_ne_zero _ nw))
      linear_combination J
    have v : V= -2*t*A := by linear_combination 2*t*z₁+4*V*tt
    refine .inr ⟨e,tt,A,?_,u,v⟩
    intro h
    rw [h,mul_zero] at u v
    exact n.elim (· u) (· v)

end QSR.Integration.Ord.AxisField.Lower.FractionTj
