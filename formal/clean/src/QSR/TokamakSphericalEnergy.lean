import QSR.TokamakSphericalMode
import QSR.TokamakRellich
import QSR.TokamakCutoffDecay
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Euclidean angular measure and finite-packet energy for the physical scalar factor. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation Set Metric Matrix MeasureTheory MvPolynomial Filter
open scoped ContDiff Topology RealInnerProductSpace
open private sqRadius sqRadiusD polynomial_partial dot_coord from QSR.TokamakSphericalMode
open private integral_div_zero from QSR.TokamakRellich
open private physical_norm_bounds from QSR.TokamakCutoffDecay
abbrev TokamakEuclidean := EuclideanSpace ℝ (Fin 3)
abbrev TokamakUnitSphere := Metric.sphere (0 : TokamakEuclidean) 1
abbrev tokamakSphereMeasure : Measure TokamakUnitSphere := (volume : Measure TokamakEuclidean).toSphere
def tokamakSpherePoint (θ : TokamakUnitSphere) : V := WithLp.equiv 2 V θ.val

private theorem point_norm (z : TokamakEuclidean) : cartLength (WithLp.equiv 2 V z) = ‖z‖ := by
  simp [cartLength,EuclideanSpace.norm_eq,dotProduct,pow_two,Real.norm_eq_abs,← abs_mul,mul_self_nonneg]

theorem tokamak_sphere_point_length (θ : TokamakUnitSphere) : cartLength (tokamakSpherePoint θ) = 1 :=
  (point_norm _).trans (mem_sphere_zero_iff_norm.mp θ.2)

theorem tokamak_polar_volume (F : Scalar) :
    (∫ x : V, F x) =
      ∫ z : TokamakUnitSphere × Ioi (0:ℝ), F (z.2.val • tokamakSpherePoint z.1)
        ∂tokamakSphereMeasure.prod (Measure.volumeIoiPow 2) := by
  let f : TokamakEuclidean → ℝ := fun x => F (WithLp.equiv 2 V x)
  let h := homeomorphUnitSphereProd TokamakEuclidean
  let g : TokamakUnitSphere × Ioi (0:ℝ) → ℝ := fun z => f (h.symm z).val
  calc
    _ = ∫ x : TokamakEuclidean, f x :=
      ((EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).integral_comp
        (EuclideanSpace.measurableEquiv (Fin 3)).measurableEmbedding F).symm
    _ = ∫ x : ({(0)}ᶜ : Set TokamakEuclidean), f x.val ∂volume.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
    _ = ∫ z, g z ∂tokamakSphereMeasure.prod (Measure.volumeIoiPow 2) := by
      have eqn := (volume : Measure TokamakEuclidean).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) g
      change (∫ x : ({(0)}ᶜ : Set TokamakEuclidean), f (h.symm (h x)).val ∂volume.comap Subtype.val) = _ at eqn
      simpa only [Homeomorph.symm_apply_apply,finrank_euclideanSpace_fin] using eqn
    _ = _ := rfl

/-- Scalar integrals with a separated physical integrand are products with the
actual Euclidean surface measure and radial density r² dr. -/
theorem tokamak_polar_separated (F : Scalar) (Y : TokamakUnitSphere → ℝ) (f : Ioi (0:ℝ) → ℝ)
    (split : ∀ (θ : TokamakUnitSphere) (r : Ioi (0:ℝ)), F (r.val • tokamakSpherePoint θ) = Y θ*f r) :
    (∫ x : V, F x) = (∫ θ, Y θ ∂tokamakSphereMeasure) * ∫ r, f r ∂Measure.volumeIoiPow 2 := by
  rw [tokamak_polar_volume]
  simpa only [split] using integral_prod_mul (μ := tokamakSphereMeasure) (ν := Measure.volumeIoiPow 2) Y f

def tokamakAngularField (P : MvPolynomial (Fin 3) ℝ) (θ : TokamakUnitSphere) := tokamakPolynomialField P (tokamakSpherePoint θ)
def tokamakAngularGram (P Q : MvPolynomial (Fin 3) ℝ) : ℝ := ∫ θ, tokamakAngularField P θ*tokamakAngularField Q θ ∂tokamakSphereMeasure

private theorem angular_continuous (P : MvPolynomial (Fin 3) ℝ) : Continuous (tokamakAngularField P) :=
  (tokamak_polynomial_smooth P).continuous.comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous.comp continuous_subtype_val)

theorem tokamak_angular_gram_energy {ι : Type*} (S : Finset ι)
    (P : ι → MvPolynomial (Fin 3) ℝ) (a : ι → ℝ) :
    (∫ θ, (∑ i ∈ S, a i*tokamakAngularField (P i) θ)^2 ∂tokamakSphereMeasure) =
      ∑ i ∈ S, ∑ j ∈ S, a i*a j*tokamakAngularGram (P i) (P j) := by
  have intg (i j : ι) : Integrable (fun θ => (a i*a j)*(tokamakAngularField (P i) θ*tokamakAngularField (P j) θ)) tokamakSphereMeasure :=
    (continuous_const.mul ((angular_continuous _).mul (angular_continuous _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have cross (θ : TokamakUnitSphere) : (∑ i ∈ S, a i*tokamakAngularField (P i) θ)^2 =
      ∑ i ∈ S, ∑ j ∈ S, (a i*a j)*(tokamakAngularField (P i) θ*tokamakAngularField (P j) θ) := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [cross]
  rw [integral_finset_sum S (fun i _ => integrable_finset_sum S fun j _ => intg i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum S (fun j _ => intg i j)]
  simp [tokamakAngularGram,integral_const_mul]

private def weight (s : ℝ) := expNegInvGlue (1-s)
private def weightSlope (s : ℝ) := ((1-s)⁻¹)^2 * expNegInvGlue (1-s)

private theorem weight_deriv (s : ℝ) : HasDerivAt weight (-weightSlope s) s := by
  have d := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) (1-s)
  simp only [Polynomial.eval_one,one_mul,Polynomial.derivative_one,sub_zero,mul_one,
    Polynomial.eval_pow,Polynomial.eval_X] at d
  have e := d.comp s ((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s))
  simpa [weight,weightSlope,Function.comp_def] using e

private theorem weight_smooth : ContDiff ℝ ∞ weight := expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
private theorem slope_smooth : ContDiff ℝ ∞ weightSlope := by
  have h := (expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) (Polynomial.X^2 : Polynomial ℝ)).comp
    ((contDiff_const (c := (1:ℝ))).sub contDiff_id)
  unfold weightSlope
  simpa [Function.comp_def] using h

private theorem length_sq (x : V) : cartLength x ^ 2 = sqRadius x :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))

private theorem compact_radial {f : ℝ → ℝ} (outside : ∀ t ≥ 1, f t = 0) :
    HasCompactSupport (fun x : V => f (sqRadius x)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:V) 1)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! lt
  have l := lt.trans_le (physical_norm_bounds x).1
  exact hx (outside _ (by nlinarith [length_sq x]))

private theorem compact_weight : HasCompactSupport (fun x : V => weight (sqRadius x)) :=
  compact_radial (fun _ h => expNegInvGlue.zero_of_nonpos (by linarith))
private theorem compact_slope : HasCompactSupport (fun x : V => weightSlope (sqRadius x)) :=
  compact_radial (fun s h => by simp [weightSlope,expNegInvGlue.zero_of_nonpos (show 1-s ≤ 0 by linarith)])

private theorem q_smooth : ContDiff ℝ ∞ sqRadius :=
  (dotCLM.contDiff.comp contDiff_id).clm_apply contDiff_id

private def fluxPoly (P Q : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :=
  P * pderiv i Q - Q * pderiv i P

private theorem flux_euler {P Q : MvPolynomial (Fin 3) ℝ} {l m : ℕ}
    (hp : P.IsHomogeneous l) (hq : Q.IsHomogeneous m) (x : V) :
    ∑ i, x i * tokamakPolynomialField (fluxPoly P Q i) x =
      ((m:ℝ)-l)*tokamakPolynomialField P x*tokamakPolynomialField Q x := by
  have euler {T : MvPolynomial (Fin 3) ℝ} {n : ℕ} (h : T.IsHomogeneous n) :
      (∑ i, x i*tokamakPolynomialField (pderiv i T) x) = (n:ℝ)*tokamakPolynomialField T x := by
    rw [← tokamak_polynomial_euler h,← eval_grad]
    simp only [dotProduct,grad,polynomial_partial]
  have h (i : Fin 3) : tokamakPolynomialField (fluxPoly P Q i) x =
    tokamakPolynomialField P x*tokamakPolynomialField (pderiv i Q) x -
    tokamakPolynomialField Q x*tokamakPolynomialField (pderiv i P) x := by
    simp [fluxPoly,tokamakPolynomialField]
  calc
    _ = tokamakPolynomialField P x*(∑ i, x i*tokamakPolynomialField (pderiv i Q) x) -
        tokamakPolynomialField Q x*(∑ i, x i*tokamakPolynomialField (pderiv i P) x) := by
          simp only [h,Fin.sum_univ_three]; ring
    _ = _ := by rw [euler hp,euler hq]; ring

/-- Green's identity with a compact smooth radial multiplier, in the corrected
Cartesian volume. The multiplier is strictly positive inside the unit ball. -/
private theorem harmonic_green_moment {P Q : MvPolynomial (Fin 3) ℝ} {l m : ℕ}
    (hp : P.IsHomogeneous l) (hq : Q.IsHomogeneous m) (different : l ≠ m)
    (lapP : ∑ i : Fin 3, pderiv i (pderiv i P) = 0) (lapQ : ∑ i : Fin 3, pderiv i (pderiv i Q) = 0) :
    (∫ x : V, weightSlope (sqRadius x)*tokamakPolynomialField P x*tokamakPolynomialField Q x) = 0 := by
  let Z (x : V) (i : Fin 3) := weight (sqRadius x)*tokamakPolynomialField (fluxPoly P Q i) x
  have sm : ContDiff ℝ ∞ Z := contDiff_pi.mpr (fun i => (weight_smooth.comp q_smooth).mul (tokamak_polynomial_smooth _))
  have compact : HasCompactSupport Z := by
    apply HasCompactSupport.of_support_subset_isCompact compact_weight
    intro x pick
    apply subset_tsupport
    intro z
    exact pick (funext (fun i => by simp [Z,z]))
  have eqPoly : (∑ i : Fin 3, pderiv i (fluxPoly P Q i)) = 0 := by
    calc
      _ = P * (∑ i : Fin 3, pderiv i (pderiv i Q)) - Q * (∑ i : Fin 3, pderiv i (pderiv i P)) := by
        simp [fluxPoly,pderiv_mul,Fin.sum_univ_three]; ring
      _ = _ := by rw [lapQ,lapP]; ring
  have dd (x : V) : QSR.TokamakRellich.div Z x =
      (-2*((m:ℝ)-l))*(weightSlope (sqRadius x)*tokamakPolynomialField P x*tokamakPolynomialField Q x) := by
    have decom (i : Fin 3) : fderiv ℝ Z x (basisVec i) i =
        -2*weightSlope (sqRadius x)*x i*tokamakPolynomialField (fluxPoly P Q i) x +
        weight (sqRadius x)*tokamakPolynomialField (pderiv i (fluxPoly P Q i)) x := by
      have ev := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp x
        (sm.differentiable (by simp) x).hasFDerivAt
      have dp := ((weight_deriv (sqRadius x)).comp_hasFDerivAt x (sqRadiusD x)).mul
        ((tokamak_polynomial_smooth (fluxPoly P Q i)).differentiable (by simp) x).hasFDerivAt
      have e := DFunLike.congr_fun (ev.fderiv.symm.trans dp.fderiv) (basisVec i)
      change fderiv ℝ Z x (basisVec i) i = _ at e
      rw [e]
      simp [dot_coord,polynomial_partial,Function.comp_def]
      ring
    have vanish : (∑ i : Fin 3, tokamakPolynomialField (pderiv i (fluxPoly P Q i)) x) = 0 := by
      simpa [tokamakPolynomialField] using congrArg (MvPolynomial.eval x) eqPoly
    change (∑ i : Fin 3, fderiv ℝ Z x (basisVec i) i) = _
    calc
      _ = (-2*weightSlope (sqRadius x))*(∑ i, x i*tokamakPolynomialField (fluxPoly P Q i) x) +
          weight (sqRadius x)*(∑ i, tokamakPolynomialField (pderiv i (fluxPoly P Q i)) x) := by
        simp only [decom,Fin.sum_univ_three]; ring
      _ = _ := by rw [flux_euler hp hq,vanish]; ring
  have integral := integral_div_zero sm compact
  simp_rw [dd] at integral
  rw [integral_const_mul] at integral
  apply (mul_eq_zero.mp integral).resolve_left
  have ne : (m:ℝ) ≠ l := by exact_mod_cast different.symm
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr ne)

private theorem polar_sq (θ : TokamakUnitSphere) (r : Ioi (0:ℝ)) :
    sqRadius (r.val • tokamakSpherePoint θ) = r.val^2 := by
  have unit : sqRadius (tokamakSpherePoint θ) = 1 := by
    rw [← length_sq,tokamak_sphere_point_length,one_pow]
  change (r.val • tokamakSpherePoint θ) ⬝ᵥ (r.val • tokamakSpherePoint θ) = _
  change tokamakSpherePoint θ ⬝ᵥ tokamakSpherePoint θ = 1 at unit
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,unit]; ring

private theorem polar_length (θ : TokamakUnitSphere) (r : Ioi (0:ℝ)) :
    cartLength (r.val • tokamakSpherePoint θ) = r.val := by
  change Real.sqrt (sqRadius _) = _
  rw [polar_sq,Real.sqrt_sq r.2.le]

/-- The mixed moment of any two homogeneous polynomials splits into its actual
spherical Gram entry and a radial integral against r² dr. -/
theorem tokamak_mixed_homogeneous_moment {P Q : MvPolynomial (Fin 3) ℝ} {l m : ℕ}
    (hp : P.IsHomogeneous l) (hq : Q.IsHomogeneous m) (W : ℝ → ℝ) :
    (∫ x : V, W (x ⬝ᵥ x)*tokamakPolynomialField P x*tokamakPolynomialField Q x) =
      tokamakAngularGram P Q * ∫ r : Ioi (0:ℝ), W (r.val^2)*r.val^(l+m) ∂Measure.volumeIoiPow 2 := by
  apply tokamak_polar_separated _ (fun θ => tokamakAngularField P θ * tokamakAngularField Q θ) _
  intro θ r
  change W (sqRadius _)*_*_ = _
  rw [polar_sq,tokamak_polynomial_homogeneous hp,tokamak_polynomial_homogeneous hq,pow_add]
  unfold tokamakAngularField
  ring

private theorem radial_positive (n : ℕ) :
    0 < ∫ x : V, weightSlope (sqRadius x)*cartLength x^n := by
  have cc : Continuous (fun x : V => weightSlope (sqRadius x)*cartLength x^n) :=
    (slope_smooth.continuous.comp q_smooth.continuous).mul
      ((Real.continuous_sqrt.comp q_smooth.continuous).pow n)
  let point : V := fun i => if i = 0 then 1/2 else 0
  have compact := compact_slope.mul_right (f' := fun x : V => cartLength x^n)
  apply integral_pos_of_integrable_nonneg_nonzero cc (cc.integrable_of_hasCompactSupport compact)
    (fun x => mul_nonneg (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)) (pow_nonneg (Real.sqrt_nonneg _) _))
    (x := point)
  have tiny : sqRadius point = 1/4 := by norm_num [point,sqRadius,dotProduct,Fin.sum_univ_three]
  have rad : 0 < cartLength point := Real.sqrt_pos.mpr (show 0 < sqRadius point by rw [tiny]; norm_num)
  apply mul_ne_zero _ (pow_ne_zero _ rad.ne')
  rw [tiny,weightSlope]
  exact mul_ne_zero (by norm_num) (expNegInvGlue.pos_of_pos (by norm_num)).ne'

private theorem radial_nonzero (n : ℕ) :
    (∫ r : Ioi (0:ℝ), weightSlope (r.val^2)*r.val^n ∂Measure.volumeIoiPow 2) ≠ 0 := by
  have split := tokamak_polar_separated (fun x : V => weightSlope (sqRadius x)*cartLength x^n)
    (fun _ => (1:ℝ)) (fun r => weightSlope (r.val^2)*r.val^n)
    (fun θ r => by dsimp only; rw [polar_sq,polar_length,one_mul])
  intro zero
  rw [zero,mul_zero] at split
  exact (radial_positive n).ne' split

/-- Solid harmonics of different degrees are orthogonal for the actual Euclidean
sphere measure. The only data are checkable polynomial identities. -/
theorem tokamak_spherical_harmonics_orthogonal {P Q : MvPolynomial (Fin 3) ℝ} {l m : ℕ}
    (hp : P.IsHomogeneous l) (hq : Q.IsHomogeneous m) (different : l ≠ m)
    (lapP : ∑ i : Fin 3, pderiv i (pderiv i P) = 0) (lapQ : ∑ i : Fin 3, pderiv i (pderiv i Q) = 0) :
    tokamakAngularGram P Q = 0 := by
  have h := harmonic_green_moment hp hq different lapP lapQ
  have eqn := tokamak_mixed_homogeneous_moment hp hq weightSlope
  exact (mul_eq_zero.mp (eqn.symm.trans h)).resolve_right (radial_nonzero _)

private theorem polar_integrable {F : Scalar} (reg : Integrable F) :
    Integrable (fun z : TokamakUnitSphere × Ioi (0:ℝ) => F (z.2.val • tokamakSpherePoint z.1))
      (tokamakSphereMeasure.prod (Measure.volumeIoiPow 2)) := by
  let f : TokamakEuclidean → ℝ := fun x => F (WithLp.equiv 2 V x)
  let h := homeomorphUnitSphereProd TokamakEuclidean
  let g : TokamakUnitSphere × Ioi (0:ℝ) → ℝ := fun z => f (h.symm z).val
  have pre : Integrable f := ((EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).integrable_comp_emb
    (EuclideanSpace.measurableEquiv (Fin 3)).measurableEmbedding).mpr reg
  have reduced := (integrableOn_iff_comap_subtypeVal ((measurableSet_singleton (0:TokamakEuclidean)).compl)).mp pre.integrableOn
  have pr := (volume : Measure TokamakEuclidean).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (Homeomorph.measurableEmbedding _) (g := g)
  have mem : Integrable (g ∘ h) (volume.comap Subtype.val) := by
    simpa only [g,Function.comp_def,Homeomorph.symm_apply_apply] using reduced
  simpa only [finrank_euclideanSpace_fin] using pr.mp mem

/-- Physical finite-packet L² decomposes into same-degree Gram blocks. Degree
multiplicity is retained. No assumed orthogonality or simultaneous diagonalization
of the input angular polynomials is required. -/
theorem tokamak_physical_packet_energy {ι : Type*} (S : Finset ι) {P : ι → MvPolynomial (Fin 3) ℝ}
    {l : ι → ℕ} (hom : ∀ i ∈ S, (P i).IsHomogeneous (l i))
    (harm : ∀ i ∈ S, ∑ j : Fin 3, pderiv j (pderiv j (P i)) = 0)
    (F : Scalar) (a : Ioi (0:ℝ) → ι → ℝ) (reg : Integrable (fun x => F x ^ 2))
    (expansion : ∀ (θ : TokamakUnitSphere) (r : Ioi (0:ℝ)),
      F (r.val • tokamakSpherePoint θ) = ∑ i ∈ S, a r i * tokamakAngularField (P i) θ) :
    (∫ x : V, F x ^ 2) = ∫ r : Ioi (0:ℝ), ∑ i ∈ S, ∑ j ∈ S.filter (fun j => l j = l i),
      a r i*a r j*tokamakAngularGram (P i) (P j) ∂Measure.volumeIoiPow 2 := by
  rw [tokamak_polar_volume (fun x => F x ^ 2),integral_prod_symm _ (polar_integrable reg)]
  apply integral_congr_ae
  filter_upwards with r
  simp_rw [expansion]
  rw [tokamak_angular_gram_energy]
  apply Finset.sum_congr rfl
  intro i hi
  apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro j hj outside
  have ne : l i ≠ l j := fun eqn => outside (Finset.mem_filter.mpr ⟨hj,eqn.symm⟩)
  rw [tokamak_spherical_harmonics_orthogonal (hom i hi) (hom j hj) ne (harm i hi) (harm j hj),mul_zero]

theorem tokamak_mode_on_ray {P : MvPolynomial (Fin 3) ℝ} {l : ℕ} (hom : P.IsHomogeneous l)
    (v : ℝ → ℝ) (θ : TokamakUnitSphere) (r : Ioi (0:ℝ)) :
    tokamakSphericalMode l v P (r.val • tokamakSpherePoint θ) =
      ((Real.sqrt r.val)⁻¹ * v (-Real.log r.val)) * tokamakAngularField P θ := by
  have pos : 0 < sqRadius (r.val • tokamakSpherePoint θ) := by rw [polar_sq]; exact pow_pos r.2 2
  have h := tokamak_spherical_mode_angular hom v pos
  simpa only [polar_length,smul_smul,inv_mul_cancel₀ (show r.val ≠ 0 from r.2.out.ne'),one_smul] using h

/-- Direct specialization to the original radial mode test functions. -/
theorem tokamak_spherical_packet_energy {ι : Type*} (S : Finset ι) {P : ι → MvPolynomial (Fin 3) ℝ}
    {l : ι → ℕ} (hom : ∀ i ∈ S, (P i).IsHomogeneous (l i))
    (harm : ∀ i ∈ S, ∑ j : Fin 3, pderiv j (pderiv j (P i)) = 0) (v : ι → ℝ → ℝ)
    (reg : Integrable (fun x => (∑ i ∈ S, tokamakSphericalMode (l i) (v i) (P i) x)^2)) :
    let a (r : Ioi (0:ℝ)) (i : ι) := (Real.sqrt r.val)⁻¹ * v i (-Real.log r.val)
    (∫ x : V, (∑ i ∈ S, tokamakSphericalMode (l i) (v i) (P i) x)^2) =
      ∫ r : Ioi (0:ℝ), ∑ i ∈ S, ∑ j ∈ S.filter (fun j => l j = l i),
        a r i*a r j*tokamakAngularGram (P i) (P j) ∂Measure.volumeIoiPow 2 := by
  intro a
  apply tokamak_physical_packet_energy S hom harm _ a reg
  intro θ r
  exact Finset.sum_congr rfl (fun i hi => tokamak_mode_on_ray (hom i hi) (v i) θ r)

private abbrev Poly := MvPolynomial (Fin 3) ℝ
private def lapPoly (P : Poly) : Poly := ∑ i : Fin 3, pderiv i (pderiv i P)
private def radiusPoly : Poly := ∑ i : Fin 3, X i^2

private theorem pderiv_comm (i j : Fin 3) (P : Poly) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [pderiv_C]
  | add p q hp hq => simp [hp,hq]
  | mul_X p k hp =>
    by_cases h : i=k <;> by_cases h' : j=k
    all_goals first | subst i | skip
    all_goals first | subst j | skip
    all_goals simp_all [pderiv_mul,Pi.single_apply] <;> ring

private theorem lap_partial (P : Poly) (i : Fin 3) :
    lapPoly (pderiv i P) = pderiv i (lapPoly P) := by
  simp only [lapPoly,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pderiv_comm j i P,pderiv_comm j i (pderiv j P)]

private theorem partial_radius (i : Fin 3) : pderiv i radiusPoly = 2*X i := by
  simp [radiusPoly,pderiv_pow,Pi.single_apply]

private theorem lap_mul_poly (P Q : Poly) :
    lapPoly (P*Q) = lapPoly P*Q+P*lapPoly Q+2*(∑ i, pderiv i P*pderiv i Q) := by
  simp [lapPoly,pderiv_mul,Fin.sum_univ_three]
  ring

private theorem lap_constant (c : ℝ) : lapPoly (C c) = 0 := by simp [lapPoly]
private theorem lap_x (i : Fin 3) : lapPoly (X i) = 0 := by
  unfold lapPoly; apply Finset.sum_eq_zero; intro j _
  by_cases h : j=i <;> simp [Pi.single_apply,h]

private theorem lap_x_mul (i : Fin 3) (P : Poly) :
    lapPoly (X i*P) = X i*lapPoly P + 2*pderiv i P := by
  rw [lap_mul_poly,lap_x]
  simp [Pi.single_apply]

private theorem lap_radius_mul {P : Poly} {n : ℕ} (hom : P.IsHomogeneous n) :
    lapPoly (radiusPoly*P) = C (6+4*(n:ℝ))*P + radiusPoly*lapPoly P := by
  have lr : lapPoly radiusPoly = 6 := by
    unfold lapPoly
    simp only [partial_radius,two_mul,map_add,pderiv_X_self,Fin.sum_univ_three]
    norm_num
  have eu := hom.sum_X_mul_pderiv
  change ∑ i : Fin 3, X i*pderiv i P = n • P at eu
  rw [lap_mul_poly,lr]
  simp_rw [partial_radius,mul_assoc,← Finset.mul_sum,eu,nsmul_eq_mul]
  simp only [map_add,map_mul,map_ofNat,map_natCast]
  ring

private theorem lap_C_mul (c : ℝ) (P : Poly) : lapPoly (C c*P) = C c*lapPoly P := by
  rw [lap_mul_poly,lap_constant]; simp

private theorem radius_hom : radiusPoly.IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ (fun i _ => by simpa using (isHomogeneous_X (R := ℝ) i).pow 2)

private theorem radius_sphere (θ : TokamakUnitSphere) : tokamakAngularField radiusPoly θ = 1 := by
  have sq := length_sq (tokamakSpherePoint θ)
  rw [tokamak_sphere_point_length,one_pow] at sq
  simpa [tokamakAngularField,radiusPoly,tokamakPolynomialField,sqRadius,dotProduct,pow_two] using sq.symm

/-- Evaluation of real Cartesian polynomials on the unit Euclidean sphere. -/
def tokamakSpherePolynomial : Poly →ₐ[ℝ] C(TokamakUnitSphere,ℝ) where
  toFun P := ⟨tokamakAngularField P,angular_continuous P⟩
  map_zero' := by ext θ; simp [tokamakAngularField,tokamakPolynomialField]
  map_one' := by ext θ; simp [tokamakAngularField,tokamakPolynomialField]
  map_mul' P Q := by ext θ; simp [tokamakAngularField,tokamakPolynomialField]
  map_add' P Q := by ext θ; simp [tokamakAngularField,tokamakPolynomialField]
  commutes' c := by ext θ; simp [tokamakAngularField,tokamakPolynomialField]

/-- The actual finite harmonic packets on the sphere (linear span, with no closure). -/
def tokamakAngularSpan : Submodule ℝ C(TokamakUnitSphere,ℝ) :=
  Submodule.span ℝ {f | ∃ (P : Poly) (n : ℕ), P.IsHomogeneous n ∧
    (∑ i : Fin 3, pderiv i (pderiv i P)) = 0 ∧ f = tokamakSpherePolynomial P}

private theorem span_harmonic {P : Poly} {n : ℕ} (hom : P.IsHomogeneous n) (harm : lapPoly P = 0) :
    tokamakSpherePolynomial P ∈ tokamakAngularSpan := Submodule.subset_span ⟨P,n,hom,harm,rfl⟩

private theorem coord_harmonic_span {P : Poly} {l : ℕ} (hom : P.IsHomogeneous l) (harm : lapPoly P = 0) (i : Fin 3) :
    tokamakSpherePolynomial (X i*P) ∈ tokamakAngularSpan := by
  cases l with
  | zero =>
    have c := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hom)
    apply span_harmonic ((isHomogeneous_X ℝ i).mul hom)
    rw [lap_x_mul,harm,c,pderiv_C]; ring
  | succ n =>
    let c : ℝ := 2/(6+4*(n:ℝ))
    let D : Poly := C c * pderiv i P
    have dhom : D.IsHomogeneous n := (hom.pderiv (i := i)).C_mul c
    have dharm : lapPoly D = 0 := by
      rw [show D = C c * pderiv i P from rfl,lap_C_mul,lap_partial,harm,map_zero,mul_zero]
    let H := X i * P - radiusPoly * D
    have hhom : H.IsHomogeneous (n+2) := by
      apply IsHomogeneous.sub
      · rw [show n+2 = 1+(n+1) by omega]; exact (isHomogeneous_X ℝ i).mul hom
      · simpa [Nat.add_comm] using radius_hom.mul dhom
    have hzero : lapPoly H = 0 := by
      have sub (A B : Poly) : lapPoly (A-B) = lapPoly A - lapPoly B := by simp [lapPoly,Finset.sum_sub_distrib]
      have norm : (6+4*(n:ℝ))*c = 2 := by dsimp [c]; field_simp
      rw [show H = X i * P - radiusPoly * D from rfl,sub,lap_x_mul,lap_radius_mul dhom,dharm,harm]
      dsimp only [D]
      rw [← mul_assoc,← map_mul,norm]; simp [map_ofNat]
    have rad : tokamakSpherePolynomial radiusPoly = 1 := ContinuousMap.ext radius_sphere
    have combine : tokamakSpherePolynomial (X i*P) = tokamakSpherePolynomial H + tokamakSpherePolynomial D := by
      dsimp only [H]; rw [map_sub,map_mul _ radiusPoly,rad]; ring
    rw [combine]
    exact tokamakAngularSpan.add_mem (span_harmonic hhom hzero) (span_harmonic dhom dharm)

private theorem coord_span {f : C(TokamakUnitSphere,ℝ)} (membership : f ∈ tokamakAngularSpan) (i : Fin 3) :
    tokamakSpherePolynomial (X i) * f ∈ tokamakAngularSpan := by
  induction membership using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨P,l,hom,harm,rfl⟩ := hf
    rw [← map_mul]
    exact coord_harmonic_span hom harm i
  | zero => simp
  | add f g _ _ hf hg => rw [mul_add]; exact tokamakAngularSpan.add_mem hf hg
  | smul c f _ hf => rw [mul_smul_comm]; exact tokamakAngularSpan.smul_mem _ hf

/-- Closure under multiplication by coordinates yields the restriction of every
polynomial in the finite harmonic span. -/
theorem tokamak_polynomial_in_harmonic_span (P : Poly) : tokamakSpherePolynomial P ∈ tokamakAngularSpan := by
  induction P using MvPolynomial.induction_on with
  | C c => exact span_harmonic (isHomogeneous_C (Fin 3) c) (lap_constant c)
  | add p q hp hq => rw [map_add]; exact tokamakAngularSpan.add_mem hp hq
  | mul_X p i hp => rw [mul_comm,map_mul]; exact coord_span hp i

private theorem sphere_separates : tokamakSpherePolynomial.range.SeparatesPoints := by
  intro a b ne
  have dif : tokamakSpherePoint a ≠ tokamakSpherePoint b :=
    fun eqn => ne (Subtype.ext ((WithLp.equiv 2 V).injective eqn))
  obtain ⟨i,ineq⟩ := Function.ne_iff.mp dif
  refine ⟨tokamakSpherePolynomial (X i),⟨_,⟨X i,rfl⟩,rfl⟩,?_⟩
  simpa [tokamakSpherePolynomial,tokamakAngularField,tokamakPolynomialField] using ineq

/-- Finite spherical-harmonic packets are uniformly dense for every continuous
scalar function on the actual sphere. -/
theorem tokamak_spherical_harmonics_uniform_dense :
    Dense (tokamakAngularSpan : Set C(TokamakUnitSphere,ℝ)) := by
  intro f
  apply closure_mono (s := (tokamakSpherePolynomial.range : Set C(TokamakUnitSphere,ℝ)))
    (fun g hg => by obtain ⟨p,rfl⟩ := hg; exact tokamak_polynomial_in_harmonic_span _) 
  exact ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ sphere_separates f

/-- Genuine L² completeness with respect to the Euclidean Haar sphere measure. -/
theorem tokamak_spherical_harmonics_L2_dense :
    DenseRange (fun f : tokamakAngularSpan => ContinuousMap.toLp 2 tokamakSphereMeasure ℝ f.val) :=
  (ContinuousMap.toLp_denseRange (α := TokamakUnitSphere) (p := 2) ℝ tokamakSphereMeasure ℝ (by norm_num)).comp
    (denseRange_subtype_val.mpr tokamak_spherical_harmonics_uniform_dense)
    (ContinuousMap.toLp 2 tokamakSphereMeasure ℝ).continuous

abbrev TokamakAngularL2 := Lp ℝ 2 tokamakSphereMeasure

private def harmonicDegreeSpan (n : ℕ) : Submodule ℝ TokamakAngularL2 :=
  Submodule.span ℝ {f | ∃ P : Poly, P.IsHomogeneous n ∧ lapPoly P = 0 ∧
    f = ContinuousMap.toLp 2 tokamakSphereMeasure ℝ (tokamakSpherePolynomial P)}

/-- The closed L² subspace generated by restrictions of degree n harmonic polynomials. -/
def tokamakHarmonicDegree (n : ℕ) : Submodule ℝ TokamakAngularL2 := (harmonicDegreeSpan n).topologicalClosure

private theorem closed_degree_orthogonal {m n : ℕ} (ne : m ≠ n) :
    (tokamakHarmonicDegree m).IsOrtho (tokamakHarmonicDegree n) := by
  have raw : (harmonicDegreeSpan m).IsOrtho (harmonicDegreeSpan n) := by
    apply Submodule.isOrtho_span.mpr
    intro f hf g hg
    obtain ⟨P,hp,lp,rfl⟩ := hf
    obtain ⟨Q,hq,lq,rfl⟩ := hg
    rw [ContinuousMap.inner_toLp]
    simpa [tokamakAngularGram,tokamakSpherePolynomial] using
      tokamak_spherical_harmonics_orthogonal hq hp ne.symm lq lp
  have left : (tokamakHarmonicDegree m).IsOrtho (harmonicDegreeSpan n) :=
    (harmonicDegreeSpan m).topologicalClosure_minimal raw.le (harmonicDegreeSpan n).isClosed_orthogonal
  exact (show (tokamakHarmonicDegree n).IsOrtho (tokamakHarmonicDegree m) from
    (harmonicDegreeSpan n).topologicalClosure_minimal left.ge (tokamakHarmonicDegree m).isClosed_orthogonal).symm

/-- Countable orthogonal decomposition by *spherical-harmonic degree* for all
of the physical angular L² space, with no completeness hypothesis on the input. -/
theorem tokamak_harmonic_hilbert_sum :
    IsHilbertSum ℝ (fun n : ℕ => tokamakHarmonicDegree n) (fun n => (tokamakHarmonicDegree n).subtypeₗᵢ) := by
  letI (n : ℕ) : CompleteSpace (tokamakHarmonicDegree n) := (harmonicDegreeSpan n).isClosed_topologicalClosure.completeSpace_coe
  apply IsHilbertSum.mkInternal
  · exact orthogonalFamily_iff_pairwise.mpr (fun _ _ ne => closed_degree_orthogonal ne)
  · let U := ⨆ n : ℕ, tokamakHarmonicDegree n
    have inU (f : C(TokamakUnitSphere,ℝ)) (hf : f ∈ tokamakAngularSpan) :
        ContinuousMap.toLp 2 tokamakSphereMeasure ℝ f ∈ U := by
      induction hf using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨P,n,hp,lap,rfl⟩ := hz
        apply (le_iSup tokamakHarmonicDegree n)
        exact (harmonicDegreeSpan n).le_topologicalClosure (Submodule.subset_span ⟨P,hp,lap,rfl⟩)
      | zero => simp
      | add f g _ _ hf hg => rw [map_add]; exact U.add_mem hf hg
      | smul c f _ hf => rw [map_smul]; exact U.smul_mem c hf
    intro f _
    apply closure_mono (t := (U : Set TokamakAngularL2)) _ (tokamak_spherical_harmonics_L2_dense f)
    rintro _ ⟨g,rfl⟩
    exact inU g.val g.property

/-- The canonical degree coefficients reconstruct every real angular L² scalar
in norm, and their squared norms sum to its squared norm (Parseval). -/
theorem tokamak_spherical_parseval (f : TokamakAngularL2) :
    let a := tokamak_harmonic_hilbert_sum.linearIsometryEquiv f
    HasSum (fun n : ℕ => (a n : TokamakAngularL2)) f ∧
      HasSum (fun n : ℕ => ‖a n‖^2) (‖f‖^2) := by
  intro a
  constructor
  · simpa only [a,LinearIsometryEquiv.symm_apply_apply] using
      tokamak_harmonic_hilbert_sum.hasSum_linearIsometryEquiv_symm a
  · have h := lp.hasSum_norm (p := (2:ENNReal)) (by norm_num) a
    simpa [a] using h

#print axioms tokamak_sphere_point_length
#print axioms tokamak_polar_volume
#print axioms tokamak_polar_separated
#print axioms tokamak_angular_gram_energy
#print axioms tokamak_mixed_homogeneous_moment
#print axioms tokamak_spherical_harmonics_orthogonal
#print axioms tokamak_physical_packet_energy
#print axioms tokamak_mode_on_ray
#print axioms tokamak_spherical_packet_energy
#print axioms tokamak_polynomial_in_harmonic_span
#print axioms tokamak_spherical_harmonics_uniform_dense
#print axioms tokamak_spherical_harmonics_L2_dense
#print axioms tokamak_harmonic_hilbert_sum
#print axioms tokamak_spherical_parseval
end QSR.Target
