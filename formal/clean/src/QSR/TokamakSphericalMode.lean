import QSR.TokamakDivCurlLaplacian
import QSR.AxisClosureMoment
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Separation of the physical three-dimensional Cartesian Laplacian on solid
spherical harmonics, with the radial coordinate t = -log r. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation Matrix Filter Set MvPolynomial
open scoped ContDiff Topology

def tokamakPolynomialField (P : MvPolynomial (Fin 3) ℝ) : Scalar :=
  fun x => MvPolynomial.eval x P

theorem tokamak_polynomial_smooth (P : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ ∞ (tokamakPolynomialField P) := by
  unfold tokamakPolynomialField
  induction P using MvPolynomial.induction_on with
  | C c => simpa [tokamakPolynomialField] using (contDiff_const : ContDiff ℝ ∞ (fun _ : V => c))
  | add p q hp hq => simpa [tokamakPolynomialField] using hp.add hq
  | mul_X p i hp => simpa [tokamakPolynomialField] using hp.mul ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff)

private theorem polynomial_partial (P : MvPolynomial (Fin 3) ℝ) (x : V) (i : Fin 3) :
    fderiv ℝ (tokamakPolynomialField P) x (basisVec i) =
      tokamakPolynomialField (pderiv i P) x := by
  have dif (Q : MvPolynomial (Fin 3) ℝ) := (tokamak_polynomial_smooth Q).differentiable (by simp) x
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [show tokamakPolynomialField (C c) = fun _ => c from funext (fun _ => eval_C c)]
    simp [tokamakPolynomialField,pderiv_C]
  | add p q hp hq =>
    have addF : tokamakPolynomialField (p+q) = fun y => tokamakPolynomialField p y + tokamakPolynomialField q y := by
      funext y; simp [tokamakPolynomialField]
    rw [addF,fderiv_add (dif p) (dif q),ContinuousLinearMap.add_apply,hp,hq]
    simp [tokamakPolynomialField]
  | mul_X p j hp =>
    let ev : V →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have mulF : tokamakPolynomialField (p*X j) = fun y => tokamakPolynomialField p y * ev y := by
      funext y; simp [tokamakPolynomialField,ev]
    rw [mulF, fderiv_mul (dif p) ev.differentiableAt,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,hp,ev.fderiv]
    by_cases e : i = j
    · subst j; simp [ev,tokamakPolynomialField,pderiv_mul,basisVec,mul_comm,add_comm]
    · simp [ev,tokamakPolynomialField,pderiv_mul,basisVec,Pi.single_apply,e,Ne.symm e,mul_comm]

/-- Harmonicity of the angular input can be checked as a polynomial identity
with the three algebraic partial derivatives of mathlib. -/
theorem tokamak_polynomial_laplacian (P : MvPolynomial (Fin 3) ℝ) (x : V) :
    tokamakLaplacian (tokamakPolynomialField P) x =
      tokamakPolynomialField (∑ i : Fin 3, pderiv i (pderiv i P)) x := by
  have term (i : Fin 3) : fderiv ℝ (fderiv ℝ (tokamakPolynomialField P)) x (basisVec i) (basisVec i) =
      tokamakPolynomialField (pderiv i (pderiv i P)) x := by
    have h := (((tokamak_polynomial_smooth P).contDiffAt (x := x)).fderiv_right
      (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt le_rfl
    have ev := (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).hasFDerivAt.comp x h.hasFDerivAt
    rw [← polynomial_partial (pderiv i P) x i,show tokamakPolynomialField (pderiv i P) =
      (fun y => fderiv ℝ (tokamakPolynomialField P) y (basisVec i)) from
      funext (fun y => (polynomial_partial P y i).symm)]
    exact (DFunLike.congr_fun ev.fderiv (basisVec i)).symm
  simp [tokamakLaplacian,term,tokamakPolynomialField]

theorem tokamak_polynomial_homogeneous {P : MvPolynomial (Fin 3) ℝ} {ℓ : ℕ}
    (hom : P.IsHomogeneous ℓ) (c : ℝ) (x : V) :
    tokamakPolynomialField P (c • x) = c^ℓ * tokamakPolynomialField P x := by
  classical
  unfold tokamakPolynomialField
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum,eval_monomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have degree : d.degree = ℓ := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hd) (hom.coeff_eq_zero h)
  simp only [Finsupp.prod,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [show (∑ i ∈ d.support, d i) = ℓ from degree]
  ring

theorem tokamak_polynomial_euler {P : MvPolynomial (Fin 3) ℝ} {ℓ : ℕ}
    (hom : P.IsHomogeneous ℓ) (x : V) :
    fderiv ℝ (tokamakPolynomialField P) x x = (ℓ : ℝ)*tokamakPolynomialField P x := by
  have path := ((tokamak_polynomial_smooth P).differentiable (by simp) (1 • x : V)).hasFDerivAt.comp_hasDerivAt 1
    ((hasDerivAt_id (1:ℝ)).smul_const x)
  have coef := ((hasDerivAt_pow ℓ (1:ℝ)).mul_const (tokamakPolynomialField P x))
  have eqf : (fun t : ℝ => tokamakPolynomialField P (t • x)) = fun t => t^ℓ * tokamakPolynomialField P x :=
    funext fun t => tokamak_polynomial_homogeneous hom t x
  change HasDerivAt (fun t : ℝ => tokamakPolynomialField P (t • x)) _ 1 at path
  rw [eqf] at path
  simpa using path.unique coef

private def sqRadius (x : V) := x ⬝ᵥ x

private theorem sqRadiusD (x : V) : HasFDerivAt sqRadius (2 • dotCLM x) x := by
  have d := dotCLM.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
  convert d using 1
  ext v
  change (2:ℕ) • (x ⬝ᵥ v) = x ⬝ᵥ v + v ⬝ᵥ x
  rw [dotProduct_comm v x,two_nsmul]

private theorem dot_coord (x : V) (i : Fin 3) : dotCLM x (basisVec i) = x i := by
  change x ⬝ᵥ basisVec i = _
  simp [basisVec]

private theorem radius_coord (x : V) (i : Fin 3) : (2 • dotCLM x) (basisVec i) = 2*x i := by
  change (2:ℕ) • (x ⬝ᵥ basisVec i) = _
  simp [basisVec,two_nsmul,two_mul]

/-- Product and chain rules in the actual three coordinate directions. The
derivatives of the arbitrary radial profile are taken in the squared radius. -/
theorem tokamak_laplacian_squared_radius_product {P : Scalar} (regular : ContDiff ℝ 2 P)
    {F F₁ F₂ : ℝ → ℝ} (dF : ∀ s > 0, HasDerivAt F (F₁ s) s)
    (ddF : ∀ s > 0, HasDerivAt F₁ (F₂ s) s) (regF : ∀ s > 0, ContDiffAt ℝ 2 F s) {x : V} (pos : 0 < x ⬝ᵥ x) :
    let s := x ⬝ᵥ x
    tokamakLaplacian (fun y => F (y ⬝ᵥ y)*P y) x =
      (4*s*F₂ s+6*F₁ s)*P x + 4*F₁ s*fderiv ℝ P x x + F s*tokamakLaplacian P x := by
  intro s
  let q : V → ℝ := sqRadius
  let H := fun y => F (q y)*P y
  let Ej (i : Fin 3) := basisVec i
  have pd (y : V) := (regular.differentiable (by norm_num) y).hasFDerivAt
  have pdd (y : V) := ((regular.contDiffAt (x := y)).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have fc (y : V) (hy : 0 < q y) := (dF _ hy).comp_hasFDerivAt y (sqRadiusD y)
  have fcc := (ddF (q x) pos).comp_hasFDerivAt x (sqRadiusD x)
  let ev (i : Fin 3) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have dv (i : Fin 3) (y : V) (hy : 0 < q y) : fderiv ℝ H y (Ej i) =
      F₁ (q y) * (2*y i)*P y + F (q y)*fderiv ℝ P y (Ej i) := by
    rw [show fderiv ℝ H y = _ from ((fc y hy).mul (pd y)).fderiv]
    simp [Ej,radius_coord,dot_coord]; ring
  have neighborhood : ∀ᶠ y in 𝓝 x, 0 < q y := continuousAt_const.eventually_lt (sqRadiusD x).continuousAt pos
  have diag (i : Fin 3) : fderiv ℝ (fderiv ℝ H) x (Ej i) (Ej i) =
      (F₂ s*(2*x i)^2+2*F₁ s)*P x +
      4*F₁ s*x i*fderiv ℝ P x (Ej i) + F s*fderiv ℝ (fderiv ℝ P) x (Ej i) (Ej i) := by
    have eqn : (fun y => fderiv ℝ H y (Ej i)) =ᶠ[𝓝 x] (fun y => F₁ (q y) * (2*y i)*P y + F (q y)*fderiv ℝ P y (Ej i)) := neighborhood.mono (fun y hy => dv i y hy)
    have hreg : DifferentiableAt ℝ (fderiv ℝ H) x := by
      have fn := regF (q x) pos
      exact (((fn.comp x (dotCLM.contDiff.comp contDiff_id |>.clm_apply contDiff_id).contDiffAt).mul
        regular.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
    have eh := (ContinuousLinearMap.apply ℝ ℝ (Ej i)).hasFDerivAt.comp x hreg.hasFDerivAt
    have ep := (ContinuousLinearMap.apply ℝ ℝ (Ej i)).hasFDerivAt.comp x (pdd x).hasFDerivAt
    have rhs := (((fcc.mul ((ev i).hasFDerivAt.const_mul 2)).mul (pd x)).add ((fc x pos).mul ep))
    have eqd := DFunLike.congr_fun (eh.fderiv.symm.trans (eqn.fderiv_eq.trans rhs.fderiv)) (Ej i)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at eqd
    rw [eqd]
    simp [Ej,ev,q,sqRadius,Function.comp_def,radius_coord,dot_coord,s,basisVec,Pi.single_apply,
      show dotCLM x (Pi.single i 1) = x i from dot_coord x i]
    ring
  change (∑ i, fderiv ℝ (fderiv ℝ H) x (Ej i) (Ej i)) = _
  simp_rw [diag]
  rw [← eval_grad]
  simp [s,Ej,grad,tokamakLaplacian,dotProduct,Fin.sum_univ_three]
  ring

/-- The logarithmic coordinate is applied to the squared Euclidean radius. -/
def tokamakModeClock (s : ℝ) := -(Real.log s)/2

theorem tokamak_mode_clock_radius {x : V} (pos : 0 < x ⬝ᵥ x) :
    tokamakModeClock (x ⬝ᵥ x) = -Real.log (cartLength x) := by
  rw [cartLength,Real.log_sqrt pos.le,tokamakModeClock]
  ring

def tokamakSphericalMode (ℓ : ℕ) (v : ℝ → ℝ) (P : MvPolynomial (Fin 3) ℝ) (x : V) : ℝ :=
  let t := tokamakModeClock (x ⬝ᵥ x)
  Real.exp (((ℓ:ℝ)+1/2)*t)*v t*tokamakPolynomialField P x

private theorem clock_first {s : ℝ} (pos : 0 < s) :
    HasDerivAt tokamakModeClock (-(1/(2*s))) s := by
  convert ((Real.hasDerivAt_log pos.ne').neg.div_const 2) using 1
  field_simp
  ring

private theorem clock_second {s : ℝ} (pos : 0 < s) :
    HasDerivAt (fun w : ℝ => -(1/(2*w))) (1/(2*s^2)) s := by
  have d := ((hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_id s).const_mul 2) (by exact mul_ne_zero (by norm_num) pos.ne')).neg
  convert d using 1
  field_simp
  ring

/-- The harmonicity here is only that of the chosen solid harmonic. There is
no equation assumed for the test function v or for the radial product. -/
theorem tokamak_spherical_mode_laplacian {P : MvPolynomial (Fin 3) ℝ} {ℓ : ℕ}
    (hom : P.IsHomogeneous ℓ) {v : ℝ → ℝ} (reg : ContDiff ℝ 2 v)
    {x : V} (pos : 0 < x ⬝ᵥ x) (harmonic : tokamakLaplacian (tokamakPolynomialField P) x = 0) :
    let s := x ⬝ᵥ x
    let t := tokamakModeClock s
    let ν : ℝ := (ℓ:ℝ)+1/2
    s * tokamakLaplacian (tokamakSphericalMode ℓ v P) x =
      Real.exp (ν*t)*tokamakPolynomialField P x*(deriv (deriv v) t - ν^2*v t) := by
  intro s t ν
  let G (w : ℝ) := Real.exp (ν*w)*v w
  let G₁ (w : ℝ) := Real.exp (ν*w)*(ν*v w+deriv v w)
  let G₂ (w : ℝ) := Real.exp (ν*w)*(ν^2*v w+2*ν*deriv v w+deriv (deriv v) w)
  have ed (w : ℝ) := ((hasDerivAt_id w).const_mul ν).exp
  have vd (w : ℝ) := (reg.differentiable (by norm_num) w).hasDerivAt
  have vdd (w : ℝ) : HasDerivAt (deriv v) (deriv (deriv v) w) w := by
    have sm : ContDiffAt ℝ 1 (deriv v) w :=
      ((reg.contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
    exact (sm.differentiableAt le_rfl).hasDerivAt
  have gd (w : ℝ) : HasDerivAt G (G₁ w) w := by
    convert (ed w).mul (vd w) using 1
    dsimp [G₁]; ring
  have gdd (w : ℝ) : HasDerivAt G₁ (G₂ w) w := by
    convert (ed w).mul (((vd w).const_mul ν).add (vdd w)) using 1
    dsimp [G₂]; ring
  let F := G ∘ tokamakModeClock
  let F₁ (s : ℝ) := G₁ (tokamakModeClock s)*(-(1/(2*s)))
  let F₂ (s : ℝ) := (G₂ (tokamakModeClock s)*(-(1/(2*s))))*(-(1/(2*s))) +
    G₁ (tokamakModeClock s)*(1/(2*s^2))
  have df (w : ℝ) (hw : 0 < w) : HasDerivAt F (F₁ w) w :=
    (gd _).comp w (clock_first hw)
  have ddf (w : ℝ) (hw : 0 < w) : HasDerivAt F₁ (F₂ w) w :=
    ((gdd _).comp w (clock_first hw)).mul (clock_second hw)
  have gf : ContDiff ℝ 2 G := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul reg
  have rf (w : ℝ) (hw : 0 < w) : ContDiffAt ℝ 2 F w :=
    gf.contDiffAt.comp w ((Real.contDiffAt_log.mpr hw.ne').neg.div_const 2)
  have e := tokamak_laplacian_squared_radius_product ((tokamak_polynomial_smooth P).of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    df ddf rf pos
  change tokamakLaplacian (tokamakSphericalMode ℓ v P) x = _ at e
  rw [e,harmonic,tokamak_polynomial_euler hom]
  change s*((4*s*F₂ s+6*F₁ s)*tokamakPolynomialField P x +
    4*F₁ s*((ℓ:ℝ)*tokamakPolynomialField P x)+F s*0) = _
  have nz : s ≠ 0 := ne_of_gt pos
  dsimp only [F₂,F₁,G₂,G₁,t,ν]
  field_simp [nz]
  ring

/-- On a physical sphere, the mode is precisely the normalized angular
polynomial times the radial r^(-1/2) factor and the chosen free profile. -/
theorem tokamak_spherical_mode_angular {P : MvPolynomial (Fin 3) ℝ} {ℓ : ℕ}
    (hom : P.IsHomogeneous ℓ) (v : ℝ → ℝ) {x : V} (pos : 0 < x ⬝ᵥ x) :
    let r := cartLength x
    let t := -Real.log r
    tokamakSphericalMode ℓ v P x =
      (Real.sqrt r)⁻¹ * v t * tokamakPolynomialField P (r⁻¹ • x) := by
  intro r t
  have rp : 0 < r := Real.sqrt_pos.mpr pos
  have ht : Real.exp t = r⁻¹ := by rw [show t = -Real.log r from rfl,Real.exp_neg,Real.exp_log rp]
  have half : Real.exp (1/2*t) = (Real.sqrt r)⁻¹ := by
    change Real.exp (1/2 * -Real.log r) = _
    rw [show 1/2 * -Real.log r = -(Real.log (Real.sqrt r)) by rw [Real.log_sqrt rp.le]; ring,
      Real.exp_neg,Real.exp_log (Real.sqrt_pos.mpr rp)]
  rw [tokamakSphericalMode,tokamak_mode_clock_radius pos,tokamak_polynomial_homogeneous hom]
  change Real.exp (((ℓ:ℝ)+1/2)*t)*v t*tokamakPolynomialField P x = _
  rw [add_mul,Real.exp_add,Real.exp_nat_mul,half,ht]
  ring

private theorem mode_reg {P : MvPolynomial (Fin 3) ℝ} {ℓ : ℕ} {v : ℝ → ℝ} (reg : ContDiff ℝ 2 v)
    {x : V} (pos : 0 < x ⬝ᵥ x) : ContDiffAt ℝ 2 (tokamakSphericalMode ℓ v P) x := by
  have q : ContDiffAt ℝ 2 sqRadius x := (dotCLM.contDiff.comp contDiff_id |>.clm_apply contDiff_id).contDiffAt
  have c : ContDiffAt ℝ 2 (fun y : V => tokamakModeClock (y ⬝ᵥ y)) x :=
    ((Real.contDiffAt_log.mpr (show sqRadius x ≠ 0 from pos.ne')).neg.div_const 2).comp x q
  exact ((Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul c)).mul
    (reg.contDiffAt.comp x c)).mul ((tokamak_polynomial_smooth P).of_le
      (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).contDiffAt

private theorem lap_sum {ι : Type*} (S : Finset ι) {F : ι → Scalar} {x : V} (h : ∀ i ∈ S, ContDiffAt ℝ 2 (F i) x) :
    tokamakLaplacian (fun y => ∑ i ∈ S, F i y) x = ∑ i ∈ S, tokamakLaplacian (F i) x := by
  have jets := iteratedFDerivWithin_sum_apply (i := 2) (𝕜 := ℝ) uniqueDiffOn_univ (mem_univ x)
    (fun i hi => (h i hi).contDiffWithinAt)
  simp only [iteratedFDerivWithin_univ] at jets
  have d (G : Scalar) (i : Fin 3) : fderiv ℝ (fderiv ℝ G) x (basisVec i) (basisVec i) =
      iteratedFDeriv ℝ 2 G x (fun _ => basisVec i) := (iteratedFDeriv_two_apply (𝕜 := ℝ) G x (fun _ => basisVec i)).symm
  unfold tokamakLaplacian
  simp_rw [d]
  rw [jets]
  simp only [ContinuousMultilinearMap.sum_apply]
  exact Finset.sum_comm

/-- Finite packets may have different degrees, solid harmonics and free radial
profiles. The identity is for the ambient Laplacian of their actual sum. -/
theorem tokamak_spherical_mode_finite_sum {ι : Type*} (S : Finset ι) {P : ι → MvPolynomial (Fin 3) ℝ}
    {ℓ : ι → ℕ} {v : ι → ℝ → ℝ} (hom : ∀ i ∈ S, (P i).IsHomogeneous (ℓ i))
    (reg : ∀ i ∈ S, ContDiff ℝ 2 (v i)) {x : V} (pos : 0 < x ⬝ᵥ x)
    (harmonic : ∀ i ∈ S, tokamakLaplacian (tokamakPolynomialField (P i)) x = 0) :
    let t := tokamakModeClock (x ⬝ᵥ x)
    (x ⬝ᵥ x)*tokamakLaplacian (fun y => ∑ i ∈ S, tokamakSphericalMode (ℓ i) (v i) (P i) y) x =
    ∑ i ∈ S, Real.exp (((ℓ i:ℝ)+1/2)*t)*tokamakPolynomialField (P i) x*
      (deriv (deriv (v i)) t - ((ℓ i:ℝ)+1/2)^2*v i t) := by
  intro t
  rw [lap_sum S (fun i hi => mode_reg (reg i hi) pos),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => tokamak_spherical_mode_laplacian (hom i hi) (reg i hi) pos (harmonic i hi)

/-- Entirely algebraic angular input for a finite packet of trial functions. -/
theorem tokamak_algebraic_harmonic_packet {ι : Type*} (S : Finset ι) {P : ι → MvPolynomial (Fin 3) ℝ}
    {ℓ : ι → ℕ} {v : ι → ℝ → ℝ} (hom : ∀ i ∈ S, (P i).IsHomogeneous (ℓ i))
    (harmonic : ∀ i ∈ S, (∑ j : Fin 3, pderiv j (pderiv j (P i))) = 0)
    (reg : ∀ i ∈ S, ContDiff ℝ 2 (v i)) {x : V} (pos : 0 < x ⬝ᵥ x) :
    let t := tokamakModeClock (x ⬝ᵥ x)
    (x ⬝ᵥ x)*tokamakLaplacian (fun y => ∑ i ∈ S, tokamakSphericalMode (ℓ i) (v i) (P i) y) x =
    ∑ i ∈ S, Real.exp (((ℓ i:ℝ)+1/2)*t)*tokamakPolynomialField (P i) x*
      (deriv (deriv (v i)) t - ((ℓ i:ℝ)+1/2)^2*v i t) :=
  tokamak_spherical_mode_finite_sum S hom reg pos (fun i hi => by
    rw [tokamak_polynomial_laplacian,harmonic i hi]; simp [tokamakPolynomialField])

#print axioms tokamak_polynomial_laplacian
#print axioms tokamak_algebraic_harmonic_packet
#print axioms tokamak_polynomial_smooth
#print axioms tokamak_polynomial_homogeneous
#print axioms tokamak_polynomial_euler
#print axioms tokamak_laplacian_squared_radius_product
#print axioms tokamak_mode_clock_radius
#print axioms tokamak_spherical_mode_laplacian
#print axioms tokamak_spherical_mode_angular
#print axioms tokamak_spherical_mode_finite_sum
end QSR.Target
