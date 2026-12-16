import RelationsTe
import ReadTe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}
variable {s U V₀ ρ z : ℂ}

theorem relateTe {a b l n t U V α β η w s z : ℂ}
    (nw : w≠0) (na : a≠0) (nt : t≠0)
    (sq : w^2= -a*b) (bal : ((n-2)*w)*s=2*a*t) (ne : n-2≠0)
    (a0 : α=16*t^2/(n-2)^2*a^2)
    (b0 : β*(b/a)*(1-n)= -2*(2*(t*U*w/a)/(n-2)-b*l-4*n*t^2/(n-2)^2-2*(V*w^2/a)))
    (e0 : η=n/2+(n-2)*(t*U*w/a)/(2*t^2))
    (z0 : 2*w*z=β/2-s^2) :
    (2*w*s)^2=α ∧ 2*(2*w*z+s^2)=β ∧ 2*w*U+n*w*s=η*(2*w*s) ∧
    (2*(n*w)-2*w)*z+U*s-2*a*V+a*l-s^2=0 := by
  have u : 2*(t*U*w/a)/(n-2)*a^2=U*s*w^2 := by
    field_simp
    linear_combination -(a*U*w)*bal
  have v : 4*n*t^2/(n-2)^2*a^2=n*s^2*w^2 := by
    field_simp
    linear_combination -n*((n-2)*w*s+2*a*t)*bal
  refine ⟨?_,by rw [z0];ring,?_,?_⟩
  · rw [a0]
    field_simp
    linear_combination 4*((n-2)*w*s+2*a*t)*bal
  · have r0 : η=n/2+(n-2)*U*w/(2*a*t) := by
      rw [e0];congr 1
      apply (div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 nt)) (mul_ne_zero (mul_ne_zero two_ne_zero na) nt)).mpr
      field_simp;ring
    rw [r0]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ)≠0) na) nt)
    rw [mul_assoc,←mul_assoc (2*a*t),mul_add (2*a*t),mul_div_cancel₀ _
      (mul_ne_zero (mul_ne_zero (by norm_num) na) nt)]
    linear_combination -(2*U*w)*bal
  apply mul_left_cancel₀ (pow_ne_zero 2 nw)
  have b2 := congrArg (· * a^2) b0
  dsimp only at b2
  rw [show β*(b/a)*(1-n)*a^2=β*b*(1-n)*a by field_simp;ring] at b2
  have d0 : (V*w^2/a)*a^2=V*w^2*a := by field_simp;ring
  linear_combination (n-1)*w^2*z0 + b2/2-u+v+2*d0+
    (a*l+(n-1)*β/2)*sq

theorem analyticTe {N E Uc Vc α β η : ℝ}
    (g : RegTe h O w x t s U V₀)
    (sc : x=(N:ℂ)*w) (nw : w≠0) (nt : t≠0)
    (ne : N≠2) (nn : N≠1) (e : t^2=(E:ℂ))
    (uc : t*U*w/(m.a:ℂ)=(Uc:ℂ)) (vc : V₀*w^2/(m.a:ℂ)=(Vc:ℂ))
    (a0 : α=16*E/(N-2)^2*m.a^2)
    (b0 : β*(m.b/m.a)= -2*(2*Uc/(N-2)-m.b*m.lam-4*N*E/(N-2)^2-2*Vc)/(1-N))
    (e0 : η=N/2+(N-2)*Uc/(2*E))
    (ng : ∀ q : ℚ, 0<q → q<1 → -(q:ℂ)*x≠x-2*w)
    (nj : ∀ q : ℚ, 0<q → q<1 → -(q:ℂ)*x≠2*x-2*w)
    (du : orderOne h O (devTe h (X h) x U))
    (dv : orderOne h O (devTe h (torque h/k h) t V₀)) :
    PairTe h O N α β η := by
  let z := ((β:ℂ)/2-s^2)/(2*w)
  have zn : 2*w*z=(β:ℂ)/2-s^2 := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero nw)
  have dn : (N:ℂ)-2≠0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  have b1 := (eq_div_iff (sub_ne_zero.mpr (Ne.symm nn))).mp b0
  have bal : (((N:ℂ)-2)*w)*s=2*(m.a:ℂ)*t := by rw [sub_mul,←sc];exact g.balance
  have z1 := relateTe (α:=(α:ℂ)) (l:=(m.lam:ℂ)) (η:=(η:ℂ)) nw
    (Complex.ofReal_ne_zero.mpr m.a_ne) nt g.sq bal dn (by rw [e,a0];push_cast;rfl)
    (by rw [uc,vc,e];simpa only [Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal b1)
    (by rw [uc,e,e0];push_cast;rfl) zn
  rw [←sc] at z1
  have nm : 2*x-2*w≠0 := by
    rw [sc,←mul_sub,←sub_one_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast nn)) nw)
  exact g.integral sc (g.first ng) (g.second ng nj nm du dv z1.2.2.2)
    du z1.1 z1.2.1 z1.2.2.1

end QSR.Integration.Ord.AxisField.Lower.FastGe
