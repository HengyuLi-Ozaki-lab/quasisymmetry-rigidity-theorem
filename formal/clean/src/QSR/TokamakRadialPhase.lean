import QSR.TokamakWeightedOperator
import QSR.TokamakSphericalMode

/-! The physical Euclidean gradient and Hessian of the common convexifying
logarithmic weight. No radial assumption on the test or its coefficients. -/
noncomputable section
namespace QSR.TokamakRellich
open QSR.LocalJet QSR.Target Matrix Set Filter
open scoped ContDiff Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open private sqRadius sqRadiusD from QSR.TokamakSphericalMode
open private matrixAction matrix_sym dot_d from QSR.TokamakRellich

def radialPhase (L k : ℝ) (o x : V) : ℝ := -L*Real.log (cartLength (x-o))+k*cartLength (x-o)

private theorem length_sq (z : V) : cartLength z ^ 2 = z ⬝ᵥ z :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (z i))

private theorem length_d (o x : V) (hr : 0 < cartLength (x-o)) :
    HasFDerivAt (fun y => cartLength (y-o)) ((cartLength (x-o))⁻¹ • dotCLM (x-o)) x := by
  have pos : 0 < (x-o) ⬝ᵥ (x-o) := by rw [← length_sq]; positivity
  have sq := (sqRadiusD (x-o)).comp x ((hasFDerivAt_id x).sub_const o)
  have ds := sq.sqrt pos.ne'
  convert ds using 1
  ext w
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,one_div,smul_eq_mul]
  change (cartLength (x-o))⁻¹*((x-o) ⬝ᵥ w) = (2*cartLength (x-o))⁻¹ * ((2:ℕ) • ((x-o) ⬝ᵥ w))
  rw [two_nsmul]
  field_simp
  ring

private theorem length_cont (o : V) : Continuous fun x => cartLength (x-o) :=
  (Real.continuous_sqrt.comp ((dotCLM.continuous.comp continuous_id).clm_apply continuous_id)).comp
    (continuous_id.sub continuous_const)

theorem radial_phase_smooth (L k : ℝ) (o x : V) (hr : 0 < cartLength (x-o)) :
    ContDiffAt ℝ ∞ (radialPhase L k o) x := by
  have zz : ContDiffAt ℝ ∞ (fun y : V => y-o) x := contDiffAt_id.sub contDiffAt_const
  have pos : 0 < (x-o) ⬝ᵥ (x-o) := by rw [← length_sq]; positivity
  have r : ContDiffAt ℝ ∞ (fun z => cartLength (z-o)) x :=
    ((dotCLM.contDiff.contDiffAt.comp _ zz).clm_apply zz).sqrt pos.ne'
  exact (contDiffAt_const.mul (r.log hr.ne')).add (contDiffAt_const.mul r)

theorem radial_phase_gradient (L k : ℝ) (o x : V) (hr : 0 < cartLength (x-o)) :
    let r := cartLength (x-o)
    grad (radialPhase L k o) x = ((-L+k*r)/r^2) • (x-o) := by
  let r := cartLength (x-o)
  have dr := length_d o x hr
  have d := ((dr.log hr.ne').const_mul (-L)).add (dr.const_mul k)
  ext i
  change fderiv ℝ (fun z => -L*Real.log (cartLength (z-o))+k*cartLength (z-o)) x (basisVec i) = _
  rw [d.fderiv]
  change -L*(r⁻¹ * (r⁻¹ * ((x-o) ⬝ᵥ basisVec i)))+k*(r⁻¹*((x-o) ⬝ᵥ basisVec i)) = ((-L+k*r)/r^2)*(x-o) i
  simp only [basisVec,dotProduct_single,mul_one]
  field_simp [show r ≠ 0 from hr.ne']
  ring

theorem radial_phase_hessian (L k : ℝ) (o x w : V) (hr : 0 < cartLength (x-o)) :
    let z := x-o
    let r := cartLength z
    fderiv ℝ (grad (radialPhase L k o)) x w =
      ((-L+k*r)/r^2) • w + ((2*L-k*r)/r^4 * (z ⬝ᵥ w)) • z := by
  let R := fun y => cartLength (y-o)
  let r := R x
  let z := x-o
  let c := fun y => (-L+k*R y)/(R y)^2
  have dr := length_d o x hr
  have dcoef : HasDerivAt (fun t : ℝ => (-L+k*t)/t^2) ((2*L-k*r)/r^3) r := by
    have dt := (((hasDerivAt_id r).const_mul k).const_add (-L)).div ((hasDerivAt_id r).pow 2)
      (pow_ne_zero 2 (show r ≠ 0 from hr.ne'))
    convert dt using 1
    dsimp
    field_simp [show r ≠ 0 from hr.ne']
    ring
  have dc := dcoef.comp_hasFDerivAt x dr
  have ds : DifferentiableAt ℝ c x := dc.differentiableAt
  have dd : fderiv ℝ c x w = ((2*L-k*r)/r^4)*(z ⬝ᵥ w) := by
    rw [show fderiv ℝ c x = _ from dc.fderiv]
    change ((2*L-k*r)/r^3)*(r⁻¹*(z ⬝ᵥ w)) = _
    field_simp [show r ≠ 0 from hr.ne']
    ring_nf
    simp
  have eqn : grad (radialPhase L k o) =ᶠ[𝓝 x] fun y => c y • (y-o) := by
    filter_upwards [(length_cont o).continuousAt.eventually (Ioi_mem_nhds hr)] with y hy
    exact radial_phase_gradient L k o y hy
  have dz : HasFDerivAt (fun y : V => y-o) (ContinuousLinearMap.id ℝ V) x := (hasFDerivAt_id x).sub_const o
  dsimp only
  rw [eqn.fderiv_eq (𝕜:=ℝ),(ds.hasFDerivAt.smul dz).fderiv]
  change c x • w + (fderiv ℝ c x w) • z = _
  rw [dd]

/-- Radial/tangential decomposition, written for the Euclidean unit vector n. -/
def radialHessian (n : V) (slope curvature : ℝ) (w : V) : V :=
  ((2*slope+curvature)*(n ⬝ᵥ w)) • n - slope • w

theorem radial_phase_normalized (L k : ℝ) (o x : V) (hr : 0 < cartLength (x-o)) :
    let r := cartLength (x-o)
    let n := r⁻¹ • (x-o)
    let h := k*r
    let p := L-h
    n ⬝ᵥ n = 1 ∧ grad (radialPhase L k o) x = (-p/r) • n ∧
      ∀ w, fderiv ℝ (grad (radialPhase L k o)) x w = r⁻¹^2 • radialHessian n p h w := by
  intro r n h p
  have rn : r ≠ 0 := hr.ne'
  have square : (x-o) ⬝ᵥ (x-o) = r^2 := (length_sq _).symm
  refine ⟨?_,?_,?_⟩
  · dsimp only [n]
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,square]
    field_simp [rn]
    ring
  · rw [radial_phase_gradient L k o x hr]
    ext i
    change ((-L+k*r)/r^2)*(x-o) i = (-p/r)*(r⁻¹*(x-o) i)
    dsimp only [p,h]
    field_simp [rn]; ring
  intro w
  rw [radial_phase_hessian L k o x w hr]
  ext i
  dsimp only [n,radialHessian]
  simp only [smul_dotProduct,smul_eq_mul,Pi.smul_apply,Pi.sub_apply,Pi.add_apply]
  change ((-L+k*r)/r^2)*w i + ((2*L-k*r)/r^4*((x-o) ⬝ᵥ w))*(x-o) i =
    r⁻¹^2*(((2*p+h)*(r⁻¹*((x-o) ⬝ᵥ w)))*(r⁻¹*(x-o) i)-p*w i)
  dsimp only [p,h]
  field_simp [rn]
  ring

/-- Both derivative terms in the integrated identity, in their original
Cartesian variables, including the derivatives of the anisotropic matrix. -/
theorem real_weight_coefficients {A : V → Jet} {φ : Scalar} {x : V}
    (hA : DifferentiableAt ℝ A x) (sym : (A x).IsSymm) (hφ : ContDiffAt ℝ ∞ φ x) :
    let g := grad φ x
    let b := flux A φ x
    (∀ w, fderiv ℝ (flux A φ) x w =
      A x *ᵥ (fderiv ℝ (grad φ) x w) + (fderiv ℝ A x w) *ᵥ g) ∧
    fderiv ℝ (energy A φ) x b = 2*(b ⬝ᵥ fderiv ℝ (grad φ) x b) +
      g ⬝ᵥ (fderiv ℝ A x b *ᵥ g) := by
  intro g b
  have du : DifferentiableAt ℝ (grad φ) x := coordGradient.differentiableAt.comp x
    ((hφ.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp))
  have db : DifferentiableAt ℝ (flux A φ) x := by
    change DifferentiableAt ℝ (fun z => matrixAction (A z) (grad φ z)) x
    exact (matrixAction.differentiableAt.comp x hA).clm_apply du
  have db' (w : V) : fderiv ℝ (flux A φ) x w =
      A x *ᵥ (fderiv ℝ (grad φ) x w) + (fderiv ℝ A x w) *ᵥ g := by
    change fderiv ℝ (fun z => matrixAction (A z) (grad φ z)) x w = _
    rw [matrixAction.fderiv_of_bilinear hA du]
    rfl
  refine ⟨db',?_⟩
  unfold energy
  rw [dot_d du db,db',dotProduct_add,matrix_sym sym]
  change _ ⬝ᵥ b + (_ ⬝ᵥ b + _) = _
  rw [dotProduct_comm b]
  ring

open private abs_dot_bound from QSR.TokamakSmoothSymbol

theorem cart_length_smul (t : ℝ) (v : V) : cartLength (t • v) = |t| * cartLength v := by
  have nn := Real.sqrt_nonneg (v ⬝ᵥ v)
  change 0 ≤ cartLength v at nn
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) nn)).mp
  change cartLength (t • v)^2 = (|t| * cartLength v)^2
  rw [length_sq,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_pow,sq_abs,length_sq]
  ring

/-- Sharp spectral upper bound for the radial Hessian, including all
tangential directions. -/
theorem radial_hessian_bound {n : V} (unit : n ⬝ᵥ n = 1) {p h : ℝ} (hp : 0 ≤ p)
    (hh : 0 ≤ h) (cap : h ≤ p) (w : V) :
    cartLength (radialHessian n p h w) ≤ 2*p*cartLength w := by
  have nlen : cartLength n = 1 := by simp [cartLength,unit]
  have wl : 0 ≤ cartLength w := Real.sqrt_nonneg _
  have CS := abs_dot_bound n w
  rw [nlen,one_mul] at CS
  have bound := pow_le_pow_left₀ (abs_nonneg _) CS 2
  rw [sq_abs] at bound
  have square : cartLength (radialHessian n p h w)^2 =
      p^2*(cartLength w)^2 + (2*p+h)*h*(n ⬝ᵥ w)^2 := by
    rw [length_sq,length_sq]
    simp only [radialHessian,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,unit,dotProduct_comm w n]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [square]
  have c : 0 ≤ (2*p+h)*h := by positivity
  have e := mul_le_mul_of_nonneg_left bound c
  have z := mul_nonneg (sub_nonneg.mpr cap) (show 0 ≤ 3*p+h by positivity)
  have f := mul_nonneg z (sq_nonneg (cartLength w))
  nlinarith only [e,f]

/-- The part of the gradient and potential energies present at A=I. The
radial rank-one term is nonnegative whenever p and h are positive. -/
theorem radial_flat_energies {n : V} (unit : n ⬝ᵥ n=1) {p h r : ℝ} (hr : 0 < r) (w : V) :
    let g := (-p/r) • n
    let H := fun v => r⁻¹^2 • radialHessian n p h v
    let m := (2*p+h)/r^2
    4*(H w ⬝ᵥ w)+2*m*(w ⬝ᵥ w) =
      (2*h*(w ⬝ᵥ w)+(8*p+4*h)*(n ⬝ᵥ w)^2)/r^2 ∧
    4*(H g ⬝ᵥ g)-2*m*(g ⬝ᵥ g) = 2*h*p^2/r^4 := by
  dsimp only [radialHessian]
  simp only [smul_dotProduct,dotProduct_smul,sub_dotProduct,smul_eq_mul,unit,mul_one]
  constructor <;> field_simp [hr.ne'] <;> ring

#print axioms cart_length_smul
#print axioms radial_hessian_bound
#print axioms radial_flat_energies
#print axioms radial_phase_normalized
#print axioms real_weight_coefficients
#print axioms radial_phase_smooth
#print axioms radial_phase_gradient
#print axioms radial_phase_hessian
end QSR.TokamakRellich
