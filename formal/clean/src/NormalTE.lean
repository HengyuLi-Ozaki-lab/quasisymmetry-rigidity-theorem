import BeforeTE
import WholeTE
import FixTE
import ShiftTE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTE
open FaceZ





open Time0s Time0t EndW0r FastGe
variable {w x t : ℂ} {r : Remaining}


theorem quadratic {E : ℂ} {B C : ℝ} (hc : C<0)
    (v : 12*E^2+(B:ℂ)*E+C=0) : E.im=0 := by
  have er := congrArg Complex.re v
  have ei := congrArg Complex.im v
  simp [pow_two,Complex.mul_im,Complex.mul_re] at ei er
  by_contra n
  have root : 24*E.re+B=0 := by
    apply mul_right_cancel₀ n
    linarith
  nlinarith [sq_nonneg E.im,sq_nonneg E.re,congrArg (· * E.re) root]

theorem preSlope {d t a w U V : ℂ} (na : a≠0) (nw : w≠0) (nr : (t^2).im≠0)
    (q : ℚ) (qd : d=(q:ℂ)) (hq : 0<q) (hd : 2*q≤1)
    (R : -4*a*w*(4*t^2+1)*(d-3)*U + 8*a*t*w^2*(d-3)*(2*d-3)*V=0)
    (H : 4*a^2*(t*w*(8*t^2*d+2*t^2-d+5)*U - w^2*d*(8*t^2*d-10*t^2+d-1)*V)=0)
    (n : U≠0 ∨ V≠0) : False := by
  have z : d-3≠0 := by rw [qd];exact_mod_cast (by linarith : q-3≠0)
  have H' : t*w*(8*t^2*d+2*t^2-d+5)*U+(-(w^2*d*(8*t^2*d-10*t^2+d-1)))*V=0 := by
    rw [neg_mul,←sub_eq_add_neg]
    exact (mul_eq_zero.mp H).resolve_left (by exact mul_ne_zero (by norm_num) (pow_ne_zero _ na))
  have x := pair R H' n
  have m₁ : 12*(t^2)^2+(16*d^2-40*d+30)*t^2+d^2-d=0 := by
    apply mul_left_cancel₀ (show 4*a*w^3*(d-3)≠0 from mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) na) (pow_ne_zero _ nw)) z)
    linear_combination x

  apply nr
  have c : (q:ℝ)^2-(q:ℝ)<0 := by
    have u : (0:ℝ)<q := by exact_mod_cast hq
    have v : 2*(q:ℝ)≤1 := by exact_mod_cast hd
    nlinarith
  apply quadratic (B:=16*(q:ℝ)^2-40*(q:ℝ)+30) c
  push_cast
  rw [qd] at m₁
  linear_combination m₁

theorem realForced {E : ℂ} {L : ℝ} (z : (1-2*E)*(L:ℂ)+1=0) : E.im=0 := by
  have l : (L:ℂ)≠0 := by
    intro n
    rw [n,mul_zero,zero_add] at z
    exact one_ne_zero z
  have h : E=(((L+1)/(2*L):ℝ):ℂ) := by
    push_cast
    apply (eq_div_iff (mul_ne_zero two_ne_zero l)).mpr
    linear_combination -z
  rw [h,Complex.ofReal_im]

theorem LocalTE.real (s : LocalTE h r O w t) (rows : FieldRows h r) : (t^2).im=0 := by
  by_contra nr
  have mt := as_member s.st.rt
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have sm : short h O (X h-c w) ∧ short h O (torque h/k h-c t) := by
    by_contra n
    obtain ⟨g,q,e,z,d,pos,bd,nn⟩ := s.tangent.broken n 1 (one_mul _).symm
    rw [mul_one] at d
    have ok := s.fixed_early g e z
    exact preSlope na s.nw nr q d pos bd
      (readPreR r g s.nw ok (rowR_small r rows s.st.base mt))
      (readPreH r g s.nw ok (rowH_small r rows s.st.base mt)) nn
  obtain ⟨g,e,z,d,M⟩ := s.tangent.full s.shear (one_mul _).symm sm
  have ok := s.fixed_one g e d z (s.riccati g M sm)
  have v := force r g s.nw ok (rowR_small r rows s.st.base mt)
    (rowH_small r rows s.st.base mt) (rowG_small r rows s.st.base mt)
  have nw := s.nw
  have n : 36*(m.a:ℂ)^4*t*w ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 na)) s.nt) nw
  have eq := (mul_eq_zero.mp v).resolve_left n
  rw [s.sq] at eq
  apply nr
  apply realForced (L:=r.p₂ 0+m.b*r.p₂ 2/m.a-m.b*m.lam+1)
  push_cast
  field_simp at eq ⊢
  apply mul_left_cancel₀ (pow_ne_zero 2 na)
  linear_combination eq

end CommonTE
end QSR.Integration.Ord.AxisField.Lower
