import QSR.Release2.front_coupling.marked_chart

/-! A single polynomial in the axial height and the squared cylindrical radius,
chosen once at one marked point. Its differential matches the flux all around
the rigid circle, irrespective of the subsequent generator time change. -/
noncomputable section
namespace QSR.FrontInvariant
open QSR.Target QSR.LocalJet QSR.FrontMark QSR.FluxTransport QSR.Rotation QSR.RotationVariation
open Set Function Filter Matrix
open scoped Topology ContDiff
open private rotate_zero rotate_deriv grad_rotate from QSR.Release2.front_coupling.marked_rotation

def height (a o x : V) := a ⬝ᵥ (x-o)
def radiusSq (a o x : V) := (a ⬝ᵥ a)*((x-o) ⬝ᵥ (x-o))-(height a o x)^2
def invariant (a o : V) (c d : ℝ) (x : V) := c*height a o x+d*radiusSq a o x

theorem radiusSq_eq (a o x : V) : radiusSq a o x=K a o x ⬝ᵥ K a o x := by
  simp only [radiusSq,height,K,cross_dot_cross,pow_two,dotProduct_comm (x-o) a]

theorem invariant_smooth (a o : V) (c d : ℝ) : ContDiff ℝ ∞ (invariant a o c d) := by
  have q : ContDiff ℝ ∞ (fun x : V => x-o) := contDiff_id.sub contDiff_const
  have h : ContDiff ℝ ∞ (height a o) := (dotCLM a).contDiff.comp q
  have n : ContDiff ℝ ∞ (fun x : V => (x-o) ⬝ᵥ (x-o)) := (dotCLM.contDiff.comp q).clm_apply q
  exact contDiff_const.mul h |>.add (contDiff_const.mul ((contDiff_const.mul n).sub (h.pow 2)))

theorem invariant_rotation (a o : V) (c d t : ℝ) (x : V) :
    invariant a o c d (rotate a o t x)=invariant a o c d x := by
  have fixed := (tokamakTurn_rigid a t).2.2 a (cross_self a)
  have h : a ⬝ᵥ tokamakTurn a t (x-o)=a ⬝ᵥ (x-o) := by
    calc
      _=tokamakTurn a t a ⬝ᵥ tokamakTurn a t (x-o) := by rw [fixed]
      _=_ := (tokamakTurn_rigid a t).1 _ _
  simp only [invariant,height,radiusSq,rotate,add_sub_cancel_left,h,(tokamakTurn_rigid a t).1]

theorem invariant_killing (a o : V) (c d : ℝ) (x : V) : act (K a o) (invariant a o c d) x=0 := by
  have path := ((invariant_smooth a o c d).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (rotate_deriv a o x 0)
  have same : invariant a o c d ∘ (fun s => rotate a o s x) = fun _ => invariant a o c d x :=
    funext fun s => invariant_rotation .. 
  rw [same,rotate_zero] at path
  exact path.unique (hasDerivAt_const ..)

private theorem action (a o x v : V) (c d : ℝ) :
    fderiv ℝ (invariant a o c d) x v = c*(a ⬝ᵥ v)+d*(2*(a ⬝ᵥ a)*((x-o) ⬝ᵥ v)-2*(a ⬝ᵥ (x-o))*(a ⬝ᵥ v)) := by
  have q := (hasFDerivAt_id (𝕜:=ℝ) x).sub_const o
  have h := (dotCLM a).hasFDerivAt.comp x q
  have n := dotCLM.hasFDerivAt_of_bilinear q q
  have D := (h.const_mul c).add (((n.const_mul (a ⬝ᵥ a)).sub (h.mul h)).const_mul d)
  have e := DFunLike.congr_fun D.fderiv v
  change fderiv ℝ (fun z : V => c*(a ⬝ᵥ (z-o))+d*((a ⬝ᵥ a)*((z-o) ⬝ᵥ (z-o))-(a ⬝ᵥ (z-o))*(a ⬝ᵥ (z-o)))) x v =
    c*(a ⬝ᵥ v)+d*((a ⬝ᵥ a)*(((x-o) ⬝ᵥ v)+(v ⬝ᵥ (x-o)))-((a ⬝ᵥ (x-o))*(a ⬝ᵥ v)+(a ⬝ᵥ (x-o))*(a ⬝ᵥ v))) at e
  change fderiv ℝ (fun z : V => c*(a ⬝ᵥ (z-o))+d*((a ⬝ᵥ a)*((z-o) ⬝ᵥ (z-o))-(a ⬝ᵥ (z-o))^2)) x v=_
  simp only [pow_two]
  rw [e,dotProduct_comm v (x-o)]
  ring

private theorem gram (a b m : V) :
    ((a ×₃ b) ⬝ᵥ (a ×₃ b)) • m =
    ((b ⬝ᵥ b)*(a ⬝ᵥ m)-(a ⬝ᵥ b)*(b ⬝ᵥ m)) • a +
    ((a ⬝ᵥ a)*(b ⬝ᵥ m)-(a ⬝ᵥ b)*(a ⬝ᵥ m)) • b + ((a ×₃ b) ⬝ᵥ m) • (a ×₃ b) := by
  funext i
  fin_cases i <;> simp [cross_apply,dotProduct,Fin.sum_univ_three] <;> ring

theorem exists_invariant_gradient {a o y m : V} (axis : a≠0) (rot : K a o y≠0)
    (normal : K a o y ⬝ᵥ m=0) : ∃ c d : ℝ, grad (invariant a o c d) y=m := by
  let b := y-o
  let n := K a o y ⬝ᵥ K a o y
  have hn : n≠0 := dotProduct_self_eq_zero.not.mpr rot
  have ha : a ⬝ᵥ a≠0 := dotProduct_self_eq_zero.not.mpr axis
  let U := (b ⬝ᵥ b)*(a ⬝ᵥ m)-(a ⬝ᵥ b)*(b ⬝ᵥ m)
  let W := (a ⬝ᵥ a)*(b ⬝ᵥ m)-(a ⬝ᵥ b)*(a ⬝ᵥ m)
  have G : n • m=U • a+W • b := by
    have g := gram a b m
    change n • m=U • a+W • b+(K a o y ⬝ᵥ m) • (K a o y) at g
    simpa [normal] using g
  let c := U/n+(W/n)*(a ⬝ᵥ b)/(a ⬝ᵥ a)
  let d := (W/n)/(2*(a ⬝ᵥ a))
  refine ⟨c,d,?_⟩
  have equal (v : V) : v ⬝ᵥ grad (invariant a o c d) y=v ⬝ᵥ m := by
    have g := congrArg (fun s : V => s ⬝ᵥ v) G
    simp only [smul_dotProduct,smul_eq_mul,add_dotProduct] at g
    rw [eval_grad,action,dotProduct_comm v m]
    change c*(a ⬝ᵥ v)+d*(2*(a ⬝ᵥ a)*(b ⬝ᵥ v)-2*(a ⬝ᵥ b)*(a ⬝ᵥ v))=m ⬝ᵥ v
    have gm : m ⬝ᵥ v=(U*(a ⬝ᵥ v)+W*(b ⬝ᵥ v))/n := (eq_div_iff hn).mpr (by linarith [g])
    rw [gm]
    dsimp only [c,d]
    field_simp [ha,hn]
    ring
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (by rw [dotProduct_sub,equal,sub_self]))

theorem physical_orbit_invariant {Ω : Set V} {B u : Field} {p ψ : Scalar} (dom : Domain Ω)
    (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {a o : V} (axis : a≠0)
    {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {y : V} (iy : y∈Ω) (pos : 0 < |ψ y-α|) (ch : alongB B y≠0)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0) :
    ∃ c d, ∀ t : ℝ, let z := rotate a o t y
      grad (invariant a o c d) z=grad ψ z ∧ ∃ b : ℝ, b≠0 ∧ K a o z=b • u z := by
  obtain ⟨_,nonzero,velocity⟩ := marked_generator_factor dom eq qs axis axisValue iy pos ch covered
  have factor (t : ℝ) := (rotate_deriv a o y t).unique (velocity t).2.2
  have base : K a o y=generatorMultiple a o u y • u y := by simpa only [rotate_zero] using factor 0
  have un : u y≠0 := by
    intro e
    have gy := qs.crossEq y iy
    rw [e,map_zero] at gy
    exact (sub_ne_zero.mp (abs_pos.mp pos)) (axisValue _ (subset_closure iy) gy.symm)
  have rot : K a o y≠0 := base ▸ smul_ne_zero (by simpa [rotate_zero] using nonzero 0) un
  have f := (smoothAt_of_near qs.flux.smoothFlux (subset_closure iy)).differentiableAt (by simp)
  have f0 : DifferentiableAt ℝ ψ (rotate a o 0 y) := by simpa only [rotate_zero] using f
  have fr := f0.hasFDerivAt.comp_hasDerivAt 0 (rotate_deriv a o y 0)
  have value : ψ ∘ (fun t => rotate a o t y)=fun _ => ψ y := funext fun t => (velocity t).2.1
  rw [value,rotate_zero] at fr
  obtain ⟨c,d,hm⟩ := exists_invariant_gradient axis rot ((eval_grad ..).trans (fr.unique (hasDerivAt_const ..)))
  refine ⟨c,d,fun t => ⟨?_,_,nonzero t,factor t⟩⟩
  have gn := grad_rotate (f:=invariant a o c d) ((invariant_smooth a o c d).differentiable (by simp) _)
    (t:=t) (x:=y) (Filter.Eventually.of_forall fun s => invariant_rotation ..)
  rw [gn,hm]
  exact (front_rotation_data dom eq qs axisValue iy pos covered t).2.2.2.1.symm

#print axioms invariant_killing
#print axioms physical_orbit_invariant
end QSR.FrontInvariant
