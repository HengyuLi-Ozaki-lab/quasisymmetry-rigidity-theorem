import QSR.TokamakRadialPhase

/-! For the anisotropic outer factor choose the multiplier so that div b + m
is exactly radial. Its gradient then costs no second derivative of the matrix. -/
noncomputable section
namespace QSR.TokamakRellich
open QSR.LocalJet QSR.Target Matrix Filter Set
open scoped ContDiff Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open private length_d length_sq length_cont from QSR.TokamakRadialPhase
open private div_smooth matrixAction from QSR.TokamakRellich
open private abs_dot_bound from QSR.TokamakSmoothSymbol

def radialSum (L k : ℝ) (o x : V) : ℝ :=
  let r := cartLength (x-o)
  (L+k*r)/r^2

def adaptedMultiplier (A : V → Jet) (L k : ℝ) (o : V) : Scalar :=
  fun x => radialSum L k o x - div (flux A (radialPhase L k o)) x

theorem adapted_multiplier_smooth {A : V → Jet} {o x : V} (L k : ℝ) (hr : 0 < cartLength (x-o))
    (hA : ContDiffAt ℝ ∞ A x) : ContDiffAt ℝ ∞ (adaptedMultiplier A L k o) x := by
  have zz : ContDiffAt ℝ ∞ (fun y : V => y-o) x := contDiffAt_id.sub contDiffAt_const
  have pos : 0 < (x-o) ⬝ᵥ (x-o) := by rw [← length_sq]; positivity
  have r : ContDiffAt ℝ ∞ (fun z => cartLength (z-o)) x :=
    ((dotCLM.contDiff.contDiffAt.comp _ zz).clm_apply zz).sqrt pos.ne'
  have sum : ContDiffAt ℝ ∞ (radialSum L k o) x :=
    (contDiffAt_const.add (contDiffAt_const.mul r)).div (r.pow 2) (pow_ne_zero _ hr.ne')
  have ph := radial_phase_smooth L k o x hr
  have g : ContDiffAt ℝ ∞ (grad (radialPhase L k o)) x :=
    coordGradient.contDiff.contDiffAt.comp x (ph.fderiv_right (by simp))
  have b : ContDiffAt ℝ ∞ (flux A (radialPhase L k o)) x := by
    change ContDiffAt ℝ ∞ (fun y => matrixAction (A y) (grad (radialPhase L k o) y)) x
    exact (matrixAction.contDiff.contDiffAt.comp x hA).clm_apply g
  exact sum.sub (div_smooth b)

/-- The mixed term of the true variable-coefficient Rellich identity has only
this explicit radial derivative, for every matrix, even before estimates. -/
theorem adapted_multiplier_derivative (A : V → Jet) (L k : ℝ) (o x w : V)
    (hr : 0 < cartLength (x-o)) :
    let r := cartLength (x-o)
    let n := r⁻¹ • (x-o)
    let h := k*r
    let p := L-h
    let b := flux A (radialPhase L k o)
    fderiv ℝ (fun y => div b y + adaptedMultiplier A L k o y) x w = -(2*p+3*h)/r^3*(n ⬝ᵥ w) := by
  intro r n h p b
  have eqn : (fun y => div b y + adaptedMultiplier A L k o y) = radialSum L k o := by
    funext y; dsimp [adaptedMultiplier,b]; ring
  have ds : HasDerivAt (fun t : ℝ => (L+k*t)/t^2) (-(2*L+k*r)/r^3) r := by
    have d := (((hasDerivAt_id r).const_mul k).const_add L).div ((hasDerivAt_id r).pow 2)
      (pow_ne_zero 2 (show r ≠ 0 from hr.ne'))
    convert d using 1
    dsimp
    field_simp [show r ≠ 0 from hr.ne']
    ring
  rw [eqn]
  change fderiv ℝ ((fun t : ℝ => (L+k*t)/t^2) ∘ (fun y => cartLength (y-o))) x w = _
  rw [(ds.comp_hasFDerivAt x (length_d o x hr)).fderiv]
  change (-(2*L+k*r)/r^3)*(r⁻¹*((x-o) ⬝ᵥ w)) = _
  dsimp only [n,p,h]
  rw [smul_dotProduct,smul_eq_mul]
  ring

private theorem trace_flat (L k : ℝ) (o x : V) (hr : 0 < cartLength (x-o)) :
    let r := cartLength (x-o)
    div (grad (radialPhase L k o)) x = (2*k*r-L)/r^2 := by
  intro r
  change (∑ i : Fin 3, fderiv ℝ (grad (radialPhase L k o)) x (basisVec i) i) = _
  simp_rw [radial_phase_hessian L k o x _ hr]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,basisVec,dotProduct_single,mul_one,Pi.single_eq_same]
  rw [Fin.sum_univ_three]
  have sq : r^2 = ((x-o) 0)^2+((x-o) 1)^2+((x-o) 2)^2 := by
    rw [show r^2 = _ from length_sq (x-o)]
    simp [dotProduct,Fin.sum_univ_three,pow_two]
  change ((-L+k*r)/r^2+(2*L-k*r)/r^4*(x-o) 0*(x-o) 0) +
    ((-L+k*r)/r^2+(2*L-k*r)/r^4*(x-o) 1*(x-o) 1) +
    ((-L+k*r)/r^2+(2*L-k*r)/r^4*(x-o) 2*(x-o) 2) = _
  calc
    _ = 3*((-L+k*r)/r^2)+(2*L-k*r)/r^4*(((x-o) 0)^2+((x-o) 1)^2+((x-o) 2)^2) := by ring
    _ = _ := by rw [← sq]; field_simp [show r ≠ 0 from hr.ne']; ring

/-- The coefficient correction is precisely the drift difference. -/
theorem adapted_multiplier_shift (A : V → Jet) (L k : ℝ) (o x : V) (hr : 0 < cartLength (x-o)) :
    let r := cartLength (x-o)
    let h := k*r
    let p := L-h
    adaptedMultiplier A L k o x - (2*p+h)/r^2 =
      div (grad (radialPhase L k o)) x - div (flux A (radialPhase L k o)) x := by
  dsimp only [adaptedMultiplier,radialSum]
  rw [trace_flat L k o x hr]
  ring

#print axioms adapted_multiplier_smooth
#print axioms adapted_multiplier_derivative
#print axioms adapted_multiplier_shift
end QSR.TokamakRellich
