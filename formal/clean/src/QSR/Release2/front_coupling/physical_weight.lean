import QSR.Release2.front_coupling.phase_hessian
import QSR.Release2.front_coupling.phase_convex

/-! Return the conjugated estimate to the original test and its actual first and second derivatives. -/
noncomputable section
namespace QSR.FrontCarleman
open QSR.LocalJet QSR.Target Smooth Set MeasureTheory
open scoped ContDiff Topology
set_option maxHeartbeats 1800000

def weighted (t : ℝ) (p f : Smooth) := integral (square (expScale t p)*f)
private theorem smooth_mul_rule (i : Fin 3) (a b : Smooth) : D i (a*b)=D i a*b+a*D i b := by
  apply Smooth.mk.injEq .. |>.mpr; exact funext (D_mul i a b)
private theorem conjugated_second (i j : Fin 3) (t : ℝ) (p f : Smooth) (x : V) :
    let e := expScale t p
    let w := e*f
    e x*D i (D j f) x=D i (D j w) x-t*D i p x*D j w x-t*D j p x*D i w x
      -t*D i (D j p) x*w x+t^2*D i p x*D j p x*w x := by
  intro e w
  dsimp only [w,e]
  rw [smooth_mul_rule j]
  simp only [D_add,D_mul,mul_val,expScale_dd,expScale_d,add_val]
  ring

theorem conjugated_laplacian (t : ℝ) (p f : Smooth) (x : V) :
    both t p (expScale t p*f) x=expScale t p x*lap f x := by
  simp only [both,sym,skew,total,symPart,skewPart,lap,add_val,sub_val,mul_val,cn_val]
  rw [smooth_mul_rule 0,smooth_mul_rule 1,smooth_mul_rule 2]
  simp only [D_add,D_mul,mul_val,expScale_dd,expScale_d,add_val]
  ring

private theorem square_five (a b c d e : ℝ) :
    (a+b+c+d+e)^2≤5*(a^2+b^2+c^2+d^2+e^2) := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),sq_nonneg (c-d),sq_nonneg (c-e),sq_nonneg (d-e)]

private theorem first_back (t : ℝ) (p f : Smooth) (x : V) :
    let e := expScale t p
    let w := e*f
    e x^2*gradSq f x≤2*gradSq w x+2*t^2*gradSq p x*w x^2 := by
  intro e w
  have per (i : Fin 3) : (e x*D i f x)^2≤2*((D i w x)^2+t^2*(D i p x)^2*(w x)^2) := by
    have d : e x*D i f x=D i w x-t*D i p x*w x := by
      simp only [w,e,D_mul,expScale_d,mul_val]; ring
    rw [d]; nlinarith only [sq_nonneg (D i w x+t*D i p x*w x)]
  simpa only [gradSq,gradProd,total_val,mul_val,Fin.sum_univ_three] using
    (show e x^2*gradSq f x≤2*gradSq w x+2*t^2*gradSq p x*w x^2 by
      simp only [gradSq,gradProd,total_val,mul_val,Fin.sum_univ_three]
      linarith only [per 0,per 1,per 2])

private theorem second_back (t : ℝ) (p f : Smooth) (x : V) :
    let e := expScale t p
    let w := e*f
    e x^2*hessSq f x ≤ 5*(hessSq w x+2*t^2*gradSq p x*gradSq w x+
       t^2*hessSq p x*w x^2+t^4*(gradSq p x)^2*w x^2) := by
  intro e w
  let X := fun i j => (e x*D i (D j f) x)^2
  let Y := fun i j => 5*((D i (D j w) x)^2 + (t*D i p x*D j w x)^2+
    (t*D j p x*D i w x)^2+(t*D i (D j p) x*w x)^2+(t^2*D i p x*D j p x*w x)^2)
  have bound (i j : Fin 3) : X i j≤Y i j := by
    unfold X Y
    rw [conjugated_second i j t p f x]
    simpa only [sub_eq_add_neg,neg_sq] using square_five (D i (D j w) x) (-(t*D i p x*D j w x))
      (-(t*D j p x*D i w x)) (-(t*D i (D j p) x*w x)) (t^2*D i p x*D j p x*w x)
  have aggregate : (∑ i,∑ j,X i j)≤ ∑ i,∑ j,Y i j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => bound i j
  calc
    _=∑ i,∑ j,X i j := by simp only [X,hessSq,total_val,square,mul_val,Fin.sum_univ_three]; ring
    _≤_ := aggregate
    _=_ := by simp only [Y,hessSq,gradSq,gradProd,total_val,square,mul_val,Fin.sum_univ_three]; ring

theorem physical_first_second_bounds (t : ℝ) (p f : Smooth) (hf : CS f) {G J : ℝ}
    (upper : ∀ x∈tsupport f.value, gradSq p x≤G)
    (curve : ∀ x∈tsupport f.value, hessSq p x≤J) :
    let w := expScale t p*f
    weighted t p (gradSq f)≤2*integral (gradSq w)+2*t^2*G*integral (square w) ∧
    weighted t p (hessSq f)≤5*(integral (hessSq w)+2*t^2*G*integral (gradSq w)+
      (t^2*J+t^4*G^2)*integral (square w)) := by
  intro w
  have hw : CS w := CS_mul_left hf
  have wg := grad_cs hw
  have ww : CS (square w) := CS_mul_right hw
  have wh := hessian_cs hw
  have point (x : V) : 0≤gradSq w x := by
    simp only [gradSq,gradProd,total_val,mul_val]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have calc1 := int_mono (a:=square (expScale t p)*gradSq f)
    (b:=cn 2*gradSq w+cn (2*t^2*G)*square w) (CS_mul_left (grad_cs hf))
    (CS_add (CS_mul_left wg) (CS_mul_left ww)) (fun x => by
      simp only [square,add_val,mul_val,cn_val]
      have h := first_back t p f x
      change _≤2*gradSq w x+2*t^2*gradSq p x*(w x)^2 at h
      by_cases mem : x∈tsupport f.value
      · nlinarith only [h,mul_le_mul_of_nonneg_right (upper x mem) (show 0≤2*t^2*(w x)^2 by positivity)]
      · have z : f x=0 := (not_mem_tsupport_iff_eventuallyEq.mp mem).self_of_nhds
        have zw : w x=0 := by simp [w,mul_val,z]
        rw [zw] at h ⊢
        nlinarith only [h])
  rw [int_add (CS_mul_left wg) (CS_mul_left ww),int_scale,int_scale] at calc1
  refine ⟨calc1,?_⟩
  let A := cn (2*t^2*G)*gradSq w
  let B := cn (t^2*J+t^4*G^2)*square w
  have ca : CS A := CS_mul_left wg
  have cb : CS B := CS_mul_left ww
  have calc2 := int_mono (a:=square (expScale t p)*hessSq f) (b:=cn 5*(hessSq w+A+B))
    (CS_mul_left (hessian_cs hf)) (CS_mul_left (CS_add (CS_add wh ca) cb)) (fun x => by
      simp only [A,B,square,add_val,mul_val,cn_val]
      have h := second_back t p f x
      change _≤5*(hessSq w x+2*t^2*gradSq p x*gradSq w x+t^2*hessSq p x*w x^2+t^4*(gradSq p x)^2*w x^2) at h
      by_cases mem : x∈tsupport f.value
      · have nn : 0≤gradSq p x := by simp only [gradSq,gradProd,total_val,mul_val]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        have sq := mul_self_le_mul_self nn (upper x mem)
        nlinarith only [h,mul_le_mul_of_nonneg_right (upper x mem) (mul_nonneg (sq_nonneg t) (point x)),
          mul_le_mul_of_nonneg_right (curve x mem) (show 0≤t^2*(w x)^2 by positivity),
          mul_le_mul_of_nonneg_right sq (show 0≤t^4*(w x)^2 by positivity)]
      · have nz : f = f := rfl
        have zero := not_mem_tsupport_iff_eventuallyEq.mp mem
        have wz : w.value =ᶠ[𝓝 x] 0 := zero.mono fun y h => by simp only [w,mul_val,h,Pi.zero_apply,mul_zero]
        have wg0 : gradSq w x=0 := by
          have dz (i) : D i w x=0 := by change fderiv ℝ w.value x _=0; rw [wz.fderiv_eq]; simp
          simp only [gradSq,gradProd,total_val,mul_val,dz,mul_zero,Finset.sum_const_zero]
        have zw : w x=0 := wz.self_of_nhds
        rw [wg0,zw] at h ⊢
        nlinarith only [h])
  rw [int_scale,int_add (CS_add wh ca) cb,int_add wh ca] at calc2
  dsimp only [A,B] at calc2
  rw [int_scale,int_scale] at calc2
  exact calc2

/-- A single smooth physical weight controls orders zero through two of the original test.
The coefficient depends only on the common phase bounds. -/
theorem physical_weighted_laplacian (p f : Smooth) (hf : CS f) {t c M K G J : ℝ}
    (large : 1≤t) (cp : 0<c) (kn : 0≤K) (gn : 0≤G) (jn : 0≤J)
    (scale : 8*(M+1)^2+K≤c*t) (hp : PhaseBounds p (tsupport f.value) c M K)
    (upper : ∀ x∈tsupport f.value, gradSq p x≤G)
    (curve : ∀ x∈tsupport f.value, hessSq p x≤J) :
    let a := (3*c)⁻¹
    let b := 4+2*G^2/(3*c)
    let constant := a+(1/2+2*G*a)+5*(b+G/2+(J+G^2)*a)
    t^3*weighted t p (square f)+t*weighted t p (gradSq f)+t⁻¹*weighted t p (hessSq f)≤
      constant*weighted t p (square (lap f)) := by
  intro a b constant
  let w := expScale t p*f
  have hw : CS w := CS_mul_left hf
  have sub : tsupport w.value⊆tsupport f.value := by
    apply closure_mono
    intro x hx nz
    apply hx
    simp [w,mul_val,show f x=0 from nz]
  have hh : PhaseBounds p (tsupport w.value) c M K :=
    ⟨fun x h => hp.gradient x (sub h),fun x h => hp.lower x (sub h),fun x h => hp.normal x (sub h),
      fun x h => hp.fourth x (sub h)⟩
  let L := weighted t p (square (lap f))
  have lhs0 : weighted t p (square f)=integral (square w) := by
    apply integral_congr_ae (ae_of_all _ (fun x => ?_))
    simp only [square,w,mul_val]; ring
  have rhs : integral (square (both t p w))=L := by
    apply integral_congr_ae (ae_of_all _ (fun x => ?_))
    simp only [square,w,mul_val,conjugated_laplacian]; ring
  have est := carleman_three_orders p w hw large cp kn scale hh (fun x hx => upper x (sub hx))
  dsimp only at est
  rw [rhs] at est
  obtain ⟨e0,e1,e2⟩ := est
  have h0 : t^3*integral (square w)≤a*L := by
    change _≤(3*c)⁻¹*L
    rw [inv_mul_eq_div,(le_div_iff₀ (by positivity : 0<3*c))]
    linarith only [e0]
  have h1 : t*integral (gradSq w)≤L/4 := by linarith only [e1]
  have tp : 0<t := by linarith
  have h2 : integral (hessSq w)≤t*(b*L) := by
    rw [inv_mul_eq_div,div_le_iff₀ tp] at e2
    simpa only [mul_comm t] using e2
  obtain ⟨back1,back2⟩ := physical_first_second_bounds t p f hf upper curve
  change weighted t p (gradSq f)≤2*integral (gradSq w)+2*t^2*G*integral (square w) at back1
  change weighted t p (hessSq f)≤5*(integral (hessSq w)+2*t^2*G*integral (gradSq w)+(t^2*J+t^4*G^2)*integral (square w)) at back2
  have r1 : t*weighted t p (gradSq f)≤(1/2+2*G*a)*L := by
    nlinarith only [mul_le_mul_of_nonneg_left back1 tp.le,h1,
      mul_le_mul_of_nonneg_left h0 (show 0≤2*G by positivity)]
  have r2 : t⁻¹*weighted t p (hessSq f)≤5*(b+G/2+(J+G^2)*a)*L := by
    rw [inv_mul_eq_div,div_le_iff₀ tp]
    have order : 0≤(t^4-t^2)*J*integral (square w) := by
      apply mul_nonneg _ (integral_square_nonneg _)
      apply mul_nonneg _ jn
      nlinarith only [mul_nonneg (sq_nonneg t) (mul_nonneg (sub_nonneg.mpr large) (show 0≤t+1 by positivity))]
    have g2 : 2*t^2*G*integral (gradSq w)≤2*t*G*(L/4) := by
      convert mul_le_mul_of_nonneg_left h1 (show 0≤2*t*G by positivity) using 1; ring
    have w2 : (t^2*J+t^4*G^2)*integral (square w)≤t*(J+G^2)*(a*L) := by
      calc
        _≤ t^4*(J+G^2)*integral (square w) := by linarith only [order]
        _≤_ := by
          convert mul_le_mul_of_nonneg_left h0 (show 0≤t*(J+G^2) by positivity) using 1; ring
    calc
      _≤_ := back2
      _≤5*(t*(b*L)+2*t*G*(L/4)+t*(J+G^2)*(a*L)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h2 g2) w2) (by norm_num)
      _=_ := by ring
  rw [lhs0]
  change _≤constant*L
  dsimp [constant]
  linarith only [r1,r2,h0]

#print axioms physical_weighted_laplacian
#print axioms conjugated_laplacian
#print axioms physical_first_second_bounds
end QSR.FrontCarleman
