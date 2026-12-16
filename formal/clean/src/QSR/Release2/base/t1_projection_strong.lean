import QSR.Release2.base.t1_projection_green
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Ordinary strong radial equations for projections of actual punctured tests. -/
noncomputable section
namespace T1Projection
open QSR.Target QSR.LocalJet Set Metric MeasureTheory Filter MvPolynomial Matrix
open scoped ContDiff Topology

private def sphereIntegral (F : ℝ × V → ℝ) (s : ℝ) :=
  ∫ θ, F (s,tokamakSpherePoint θ) ∂tokamakSphereMeasure
private def parameterDerivative (F : ℝ × V → ℝ) (z : ℝ × V) := fderiv ℝ F z (1,0)

private theorem sphere_continuous : Continuous tokamakSpherePoint :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous.comp continuous_subtype_val

private theorem parameter_smooth {F : ℝ × V → ℝ} (sm : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (parameterDerivative F) := (sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem sphere_integral_deriv {F : ℝ × V → ℝ} (sm : ContDiff ℝ ∞ F) (s : ℝ) :
    HasDerivAt (sphereIntegral F) (sphereIntegral (parameterDerivative F) s) s := by
  let D := parameterDerivative F
  let pull (G : ℝ × V → ℝ) (t : ℝ) (θ : TokamakUnitSphere) := G (t,tokamakSpherePoint θ)
  have cs {G : ℝ × V → ℝ} (cg : Continuous G) (t : ℝ) : Continuous (pull G t) :=
    cg.comp (continuous_const.prodMk sphere_continuous)
  have cd := (parameter_smooth sm).continuous
  have joint : Continuous (fun q : ℝ × TokamakUnitSphere => ‖pull D q.1 q.2‖) :=
    (cd.comp (continuous_fst.prodMk (sphere_continuous.comp continuous_snd))).norm
  obtain ⟨M,hm⟩ := ((isCompact_closedBall s 1).prod isCompact_univ).bddAbove_image joint.continuousOn
  have part (t : ℝ) (θ : TokamakUnitSphere) : HasDerivAt (fun w => pull F w θ) (pull D t θ) t := by
    have v := (hasDerivAt_id t).prodMk (hasDerivAt_const t (tokamakSpherePoint θ))
    exact (sm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t v
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := tokamakSphereMeasure)
    (F := pull F) (F' := pull D) (bound := fun _ => M) (zero_lt_one : 0 < (1:ℝ))
    (Eventually.of_forall fun t => (cs sm.continuous t).aestronglyMeasurable)
    ((cs sm.continuous s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cs cd s).aestronglyMeasurable
    (ae_of_all _ fun θ t ht => hm ⟨(t,θ), ⟨ball_subset_closedBall ht,mem_univ θ⟩,rfl⟩)
    (integrable_const M) (ae_of_all _ fun θ t _ => part t θ)).2

private theorem sphere_integral_smooth {F : ℝ × V → ℝ} (sm : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (sphereIntegral F) := by
  apply contDiff_all_iff_nat.mpr _ ⊤
  intro k
  induction k generalizing F with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s => (sphere_integral_deriv sm s).continuousAt)
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun s => (sphere_integral_deriv sm s).differentiableAt, by simp,?_⟩
    rw [show deriv (sphereIntegral F) = sphereIntegral (parameterDerivative F) from
      funext (fun s => (sphere_integral_deriv sm s).deriv)]
    exact ih (parameter_smooth sm)

/-- Smooth angular projection in the actual radial variable; the compact
sphere supplies a local uniform bound at every differentiation step. -/
theorem angular_projection_smooth (P : MvPolynomial (Fin 3) ℝ) {u : Scalar} (su : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun s : ℝ =>
      ∫ θ, u (s • tokamakSpherePoint θ)*tokamakAngularField P θ ∂tokamakSphereMeasure) :=
  sphere_integral_smooth ((su.comp (contDiff_fst.smul contDiff_snd)).mul
    ((tokamak_polynomial_smooth P).comp contDiff_snd))

private theorem laplacian_smooth {u : Scalar} (su : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (tokamakLaplacian u) := by
  apply ContDiff.sum
  intro i _
  exact ((((su.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := basisVec i))).clm_apply (contDiff_const (c := basisVec i)))

private theorem ibp {f g : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) :
    (∫ t, f t*deriv g t) = -(∫ t, deriv f t*g t) := by
  have df := (contDiff_infty_iff_deriv.mp sf).2
  have dg := (contDiff_infty_iff_deriv.mp sg).2
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t => (sf.differentiable (by simp) t).hasDerivAt) (fun t => (sg.differentiable (by simp) t).hasDerivAt)
    ((sf.continuous.mul dg.continuous).integrable_of_hasCompactSupport cg.deriv.mul_left)
    ((df.continuous.mul sg.continuous).integrable_of_hasCompactSupport cg.mul_left)
    ((sf.continuous.mul sg.continuous).integrable_of_hasCompactSupport cg.mul_left)

/-- Two ordinary integrations by parts and the fundamental lemma of the calculus
of variations upgrade the weak equation on R to equality at every point. -/
theorem strong_of_smooth_weak {b c : ℝ → ℝ} {ν : ℝ} (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c)
    (weak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        (∫ t, b t*η t) = ∫ t, c t*(deriv (deriv η) t-ν^2*η t)) :
    ∀ t, deriv (deriv c) t = b t + ν^2*c t := by
  have dc := (contDiff_infty_iff_deriv.mp sc).2
  have ddc := (contDiff_infty_iff_deriv.mp dc).2
  have sr : Continuous (fun t => b t + ν^2*c t) := sb.continuous.add (continuous_const.mul sc.continuous)
  have pair (η : ℝ → ℝ) (se : ContDiff ℝ ∞ η) (ce : HasCompactSupport η) :
      (∫ t, η t • deriv (deriv c) t) = ∫ t, η t • (b t + ν^2*c t) := by
    have de := (contDiff_infty_iff_deriv.mp se).2
    have dde := (contDiff_infty_iff_deriv.mp de).2
    have iu {f : ℝ → ℝ} (cf : Continuous f) {g : ℝ → ℝ} (sg : Continuous g) (cg : HasCompactSupport g) :
        Integrable (fun t => f t*g t) := (cf.mul sg).integrable_of_hasCompactSupport cg.mul_left
    have h := weak η se ce
    have ij := ibp sc de ce.deriv
    have ik := ibp dc se ce
    have h1 : (∫ t, c t*(deriv (deriv η) t-ν^2*η t)) =
        (∫ t, c t*deriv (deriv η) t) - ∫ t, (ν^2*c t)*η t := by
      rw [← integral_sub (iu sc.continuous dde.continuous ce.deriv.deriv)
        (iu (continuous_const.mul sc.continuous) se.continuous ce)]
      apply integral_congr_ae; filter_upwards with t; ring
    have h2 : (∫ t, η t • (b t+ν^2*c t)) = (∫ t, b t*η t)+(∫ t, (ν^2*c t)*η t) := by
      rw [← integral_add (iu sb.continuous se.continuous ce) (iu (continuous_const.mul sc.continuous) se.continuous ce)]
      apply integral_congr_ae; filter_upwards with t; simp only [smul_eq_mul]; ring
    rw [h2,show (∫ t, η t • deriv (deriv c) t) = ∫ t, deriv (deriv c) t * η t from
      integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)]
    linarith
  have ae := ae_eq_of_integral_contDiff_smul_eq (μ := (volume : Measure ℝ)) ddc.continuous.locallyIntegrable
    sr.locallyIntegrable pair
  exact congrFun ((Continuous.ae_eq_iff_eq volume ddc.continuous sr).mp ae)

/-- The two actual weak_log_mode coefficients of every smooth compactly
supported punctured Cartesian test are C∞ and satisfy the strong radial ODE. -/
theorem strong_log_mode {P : MvPolynomial (Fin 3) ℝ} {l : ℕ} (hom : P.IsHomogeneous l)
    (harm : (∑ i : Fin 3, pderiv i (pderiv i P)) = 0)
    {u : Scalar} (cu : HasCompactSupport u) (su : ContDiff ℝ ∞ u)
    (inside : ∀ x ∈ tsupport u, 0 < x ⬝ᵥ x) :
    let r := fun t : ℝ => Real.exp (-t)
    let angular := fun (f : Scalar) (s : ℝ) => ∫ θ, f (s • tokamakSpherePoint θ)*tokamakAngularField P θ ∂tokamakSphereMeasure
    let b := fun t => (r t)^2*Real.sqrt (r t)*angular (tokamakLaplacian u) (r t)
    let c := fun t => Real.sqrt (r t)*angular u (r t)
    let ν := (l:ℝ)+1/2
    ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ b ∧ ∀ t, deriv (deriv c) t = b t + ν^2*c t := by
  intro r angular b c ν
  have rs : ContDiff ℝ ∞ r := Real.contDiff_exp.comp contDiff_id.neg
  have root : ContDiff ℝ ∞ (fun t => Real.sqrt (r t)) := rs.sqrt (fun t => (Real.exp_pos (-t)).ne')
  have sc : ContDiff ℝ ∞ c := root.mul ((angular_projection_smooth P su).comp rs)
  have sb : ContDiff ℝ ∞ b := ((rs.pow 2).mul root).mul ((angular_projection_smooth P (laplacian_smooth su)).comp rs)
  exact ⟨sc,sb,strong_of_smooth_weak sb sc (fun _ se _ => weak_log_mode hom harm se cu su inside)⟩

#print axioms angular_projection_smooth
#print axioms strong_of_smooth_weak
#print axioms strong_log_mode
end T1Projection
