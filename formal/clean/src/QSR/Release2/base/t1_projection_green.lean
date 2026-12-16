import QSR.TokamakSphericalEnergy
import Mathlib.MeasureTheory.Function.Jacobian

/-! A weak radial equation for arbitrary smooth punctured Cartesian tests.
No angular expansion of the test is assumed or differentiated. -/
noncomputable section
namespace T1Projection
open QSR.LocalJet QSR.Target QSR.TokamakRellich Set Matrix MeasureTheory Filter MvPolynomial
open scoped ContDiff Topology
open private div_add div_smooth integral_div_zero integrate_near_test from QSR.TokamakRellich
open private sqRadius from QSR.TokamakSphericalMode
open private polar_length polar_sq polar_integrable from QSR.TokamakSphericalEnergy

private theorem grad_s {f : Scalar} {x : V} (s : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (grad f) x :=
  coordGradient.contDiff.contDiffAt.comp x (s.fderiv_right (by simp))

private theorem trace_lap {u : Scalar} {x : V} (s : ContDiffAt ℝ ∞ u x) :
    div (grad u) x = tokamakLaplacian u x := by
  have d := (s.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have g : fderiv ℝ (grad u) x = coordGradient.comp (fderiv ℝ (fderiv ℝ u) x) :=
    (coordGradient.hasFDerivAt.comp x d.hasFDerivAt).fderiv
  change (∑ i : Fin 3, fderiv ℝ (grad u) x (basisVec i) i) = _
  simp only [g]; rfl

private theorem lap_cont {u : Scalar} {x : V} (s : ContDiffAt ℝ ∞ u x) : ContinuousAt (tokamakLaplacian u) x := by
  have h (i : Fin 3) : ContinuousAt (fun y => fderiv ℝ (fderiv ℝ u) y (basisVec i) (basisVec i)) x :=
    (((s.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).clm_apply
    (contDiffAt_const (c:=basisVec i)) |>.clm_apply (contDiffAt_const (c:=basisVec i))).continuousAt
  change ContinuousAt (fun y => ∑ i : Fin 3, fderiv ℝ (fderiv ℝ u) y (basisVec i) (basisVec i)) x
  simpa only [Fin.sum_univ_three] using ((h 0).add (h 1)).add (h 2)

private theorem div_product {c : Scalar} {F : Field} {x : V} (dc : DifferentiableAt ℝ c x)
    (df : DifferentiableAt ℝ F x) : div (fun y => c y • F y) x = fderiv ℝ c x (F x) + c x*div F x :=
  QSR.VacuumRank.div_smul dc df

theorem punctured_green {u v : Scalar} (cu : HasCompactSupport u) (su : ContDiff ℝ ∞ u)
    (sv : ∀ x ∈ tsupport u, ContDiffAt ℝ ∞ v x) :
    Integrable (fun x => tokamakLaplacian u x * v x) ∧ Integrable (fun x => u x * tokamakLaplacian v x) ∧
      (∫ x, tokamakLaplacian u x * v x) = ∫ x, u x * tokamakLaplacian v x := by
  let F := fun x => v x • grad u x + (-u x) • grad v x
  have zdata {x : V} (hx : x ∉ tsupport u) : u =ᶠ[𝓝 x] 0 ∧ grad u =ᶠ[𝓝 x] 0 ∧
      tokamakLaplacian u =ᶠ[𝓝 x] 0 := by
    have z := not_mem_tsupport_iff_eventuallyEq.mp hx
    refine ⟨z,?_,?_⟩
    · filter_upwards [z.fderiv (𝕜:=ℝ)] with y d
      ext i; simp [grad,d]
    · have fd : fderiv ℝ u =ᶠ[𝓝 x] 0 := by simpa using z.fderiv (𝕜:=ℝ)
      filter_upwards [fd.fderiv (𝕜:=ℝ)] with y dy
      simp [tokamakLaplacian,dy]
  have fz {x : V} (hx : x ∉ tsupport u) : F =ᶠ[𝓝 x] 0 := by
    obtain ⟨z,g,_⟩ := zdata hx
    filter_upwards [z,g] with y u0 g0; simp [F,u0,g0]
  have sf : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases m : x ∈ tsupport u
    · exact ((sv x m).smul (grad_s su.contDiffAt)).add (su.contDiffAt.neg.smul (grad_s (sv x m)))
    exact contDiffAt_const.congr_of_eventuallyEq (fz m)
  have cf : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact cu fun x hx => by
    by_contra n; exact hx (fz n).self_of_nhds
  have il : Integrable (fun x => tokamakLaplacian u x * v x) := by
    apply integrate_near_test cu (fun x hx => (lap_cont su.contDiffAt).mul (sv x hx).continuousAt)
    intro x hx; filter_upwards [(zdata hx).2.2] with y hy; simp [hy]
  have ir : Integrable (fun x => u x*tokamakLaplacian v x) := by
    apply integrate_near_test cu (fun x hx => su.continuous.continuousAt.mul (lap_cont (sv x hx)))
    intro x hx; filter_upwards [(zdata hx).1] with y hy; simp [hy]
  have eq (x : V) : tokamakLaplacian u x * v x-u x*tokamakLaplacian v x = div F x := by
    by_cases m : x ∈ tsupport u
    · have a := su.contDiffAt.differentiableAt (x:=x) (by simp : (1:WithTop ℕ∞) ≤ ∞)
      have b := (sv x m).differentiableAt (by simp : (1:WithTop ℕ∞) ≤ ∞)
      have g := (grad_s (su.contDiffAt (x:=x))).differentiableAt (by simp : (1:WithTop ℕ∞) ≤ ∞)
      have h := (grad_s (sv x m)).differentiableAt (by simp : (1:WithTop ℕ∞) ≤ ∞)
      change _ = div (fun y => v y • grad u y + (-u y) • grad v y) x
      rw [div_add (b.smul g) (a.neg.smul h),div_product b g,div_product a.neg h,
        a.hasFDerivAt.neg.fderiv,trace_lap su.contDiffAt,trace_lap (sv x m)]
      simp only [ContinuousLinearMap.neg_apply,← eval_grad]
      rw [dotProduct_comm (grad v x) (grad u x)]
      ring
    obtain ⟨u0,_,l0⟩ := zdata m
    have dz : div F x = 0 := by
      change (∑ i : Fin 3, fderiv ℝ F x (basisVec i) i) = 0
      simp [(fz m).fderiv_eq (𝕜:=ℝ)]
    simp [u0.self_of_nhds,l0.self_of_nhds,dz]
  have zero := (integral_congr_ae (ae_of_all _ eq)).trans (integral_div_zero sf cf)
  rw [integral_sub il ir] at zero
  exact ⟨il,ir,sub_eq_zero.mp zero⟩

private theorem mode_smooth {P : MvPolynomial (Fin 3) ℝ} {l : ℕ} {η : ℝ → ℝ}
    (s : ContDiff ℝ ∞ η) {x : V} (pos : 0 < x ⬝ᵥ x) : ContDiffAt ℝ ∞ (tokamakSphericalMode l η P) x := by
  have q : ContDiffAt ℝ ∞ sqRadius x := (dotCLM.contDiff.comp contDiff_id |>.clm_apply contDiff_id).contDiffAt
  have c : ContDiffAt ℝ ∞ (fun y : V => tokamakModeClock (y ⬝ᵥ y)) x :=
    ((Real.contDiffAt_log.mpr (show sqRadius x ≠ 0 from pos.ne')).neg.div_const 2).comp x q
  exact ((Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul c)).mul
    (s.contDiffAt.comp x c)).mul (tokamak_polynomial_smooth P).contDiffAt

/-- Weak radial equation on the actual sphere with volume measure r²dr.
Smooth u is arbitrary, η is an arbitrary smooth radial test. -/
theorem spherical_weak_projection {P : MvPolynomial (Fin 3) ℝ} {l : ℕ} (hom : P.IsHomogeneous l)
    (harm : (∑ i : Fin 3, pderiv i (pderiv i P)) = 0) {η : ℝ → ℝ} (se : ContDiff ℝ ∞ η)
    {u : Scalar} (cu : HasCompactSupport u) (su : ContDiff ℝ ∞ u)
    (inside : ∀ x ∈ tsupport u, 0 < x ⬝ᵥ x) :
    let Y := tokamakAngularField P
    let ν : ℝ := (l:ℝ)+1/2
    let T := fun r : Ioi (0:ℝ) => -Real.log r.val
    let c := fun (f : Scalar) (r : Ioi (0:ℝ)) => ∫ θ, f (r.val • tokamakSpherePoint θ)*Y θ ∂tokamakSphereMeasure
    (∫ r : Ioi (0:ℝ), ((Real.sqrt r.val)⁻¹*η (T r))*c (tokamakLaplacian u) r ∂Measure.volumeIoiPow 2) =
      ∫ r : Ioi (0:ℝ), ((Real.sqrt r.val)⁻¹/r.val^2*(deriv (deriv η) (T r)-ν^2*η (T r)))*c u r
        ∂Measure.volumeIoiPow 2 := by
  intro Y ν T c
  let q := tokamakSphericalMode l η P
  let dη := fun t => deriv (deriv η) t-ν^2*η t
  have e := punctured_green cu su (fun x hx => mode_smooth (P:=P) (l:=l) se (inside x hx))
  have lap (θ : TokamakUnitSphere) (r : Ioi (0:ℝ)) :
      tokamakLaplacian q (r.val • tokamakSpherePoint θ) =
        ((Real.sqrt r.val)⁻¹/r.val^2*dη (T r))*Y θ := by
    let x := r.val • tokamakSpherePoint θ
    have s : x ⬝ᵥ x = r.val^2 := polar_sq θ r
    have pos : 0 < x ⬝ᵥ x := s.symm ▸ pow_pos r.2 2
    have hp : tokamakLaplacian (tokamakPolynomialField P) x = 0 := by
      rw [tokamak_polynomial_laplacian,harm]; simp [tokamakPolynomialField]
    have L := tokamak_spherical_mode_laplacian hom (se.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) pos hp
    have eq : (x ⬝ᵥ x)*tokamakLaplacian q x = tokamakSphericalMode l dη P x := by
      change (x ⬝ᵥ x)*tokamakLaplacian (tokamakSphericalMode l η P) x = _
      rw [L]; dsimp only [tokamakSphericalMode,dη,ν]; ring
    rw [s,show tokamakSphericalMode l dη P x = _ from tokamak_mode_on_ray hom dη θ r] at eq
    change tokamakLaplacian q x = _
    calc
      _ = (((Real.sqrt r.val)⁻¹*dη (T r))*Y θ)/r.val^2 := (eq_div_iff (pow_ne_zero _ r.2.out.ne')).mpr (by rw [mul_comm]; exact eq)
      _ = _ := by ring
  obtain ⟨lf,rf,ew⟩ := e
  rw [tokamak_polar_volume _,tokamak_polar_volume (fun x => u x*tokamakLaplacian q x),
    integral_prod_symm _ (polar_integrable lf),integral_prod_symm _ (polar_integrable rf)] at ew
  convert ew using 1
  · apply integral_congr_ae
    filter_upwards with r
    dsimp only [c]; rw [← integral_const_mul]
    apply integral_congr_ae; filter_upwards with θ
    rw [tokamak_mode_on_ray hom]; dsimp only [T,Y]; ring
  · apply integral_congr_ae
    filter_upwards with r
    dsimp only [c]; rw [← integral_const_mul]
    apply integral_congr_ae; filter_upwards with θ
    rw [lap]; dsimp only [dη]; ring

/-- In physical dimension three the logarithmic clock carries r²dr to
r³dt with r=exp(-t). This is the actual radial Haar disintegration. -/
theorem log_radius_volume (f : ℝ → ℝ) :
    (∫ r : Ioi (0:ℝ), f r.val ∂Measure.volumeIoiPow 2) =
    ∫ t : ℝ, (Real.exp (-t))^3*f (Real.exp (-t)) := by
  have first : (∫ r : Ioi (0:ℝ), f r.val ∂Measure.volumeIoiPow 2) =
      ∫ r in Ioi (0:ℝ), r^2*f r := by
    simp only [Measure.volumeIoiPow,ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul,
      integral_subtype_comap measurableSet_Ioi (fun r : ℝ => Real.toNNReal (r^2) • f r)]
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change Real.toNNReal (r^2) • f r = r^2*f r
      rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg _),smul_eq_mul]
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal
  let radius := fun t : ℝ => Real.exp (-t)
  have bij : radius '' (univ : Set ℝ) = Ioi (0:ℝ) := by
    ext r; constructor
    · rintro ⟨t,_,rfl⟩; exact Real.exp_pos _
    · intro hr; exact ⟨-Real.log r,mem_univ _,by simp [radius,Real.exp_log hr.out]⟩
  have der (t : ℝ) : HasDerivAt radius (-radius t) t := by simpa [radius] using (hasDerivAt_id t).neg.exp
  have inj : Function.Injective radius := fun _ _ eq => neg_injective (Real.exp_injective eq)
  have changeVar := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (der t).hasDerivWithinAt) inj.injOn (fun r : ℝ => r^2*f r)
  rw [bij,setIntegral_univ] at changeVar
  apply first.trans (changeVar.trans ?_)
  apply integral_congr_ae
  filter_upwards with t
  simp [radius,smul_eq_mul,abs_of_pos (Real.exp_pos _)]
  ring

/-- The coefficient of the physical Laplacian and that of the original test
satisfy the separated differential equation in distributions on the real line. -/
theorem weak_log_mode {P : MvPolynomial (Fin 3) ℝ} {l : ℕ} (hom : P.IsHomogeneous l)
    (harm : (∑ i : Fin 3, pderiv i (pderiv i P)) = 0) {η : ℝ → ℝ} (se : ContDiff ℝ ∞ η)
    {u : Scalar} (cu : HasCompactSupport u) (su : ContDiff ℝ ∞ u)
    (inside : ∀ x ∈ tsupport u, 0 < x ⬝ᵥ x) :
    let r := fun t : ℝ => Real.exp (-t)
    let angular := fun (f : Scalar) (s : ℝ) => ∫ θ, f (s • tokamakSpherePoint θ)*tokamakAngularField P θ ∂tokamakSphereMeasure
    let b := fun t => (r t)^2*Real.sqrt (r t)*angular (tokamakLaplacian u) (r t)
    let c := fun t => Real.sqrt (r t)*angular u (r t)
    let ν := (l:ℝ)+1/2
    (∫ t, b t*η t) = ∫ t, c t*(deriv (deriv η) t-ν^2*η t) := by
  intro r angular b c ν
  let F := fun s : ℝ => ((Real.sqrt s)⁻¹*η (-Real.log s))*angular (tokamakLaplacian u) s
  let G := fun s : ℝ => ((Real.sqrt s)⁻¹/s^2*(deriv (deriv η) (-Real.log s)-ν^2*η (-Real.log s)))*angular u s
  have eq := spherical_weak_projection hom harm se cu su inside
  change (∫ s : Ioi (0:ℝ), F s.val ∂Measure.volumeIoiPow 2) = ∫ s : Ioi (0:ℝ), G s.val ∂Measure.volumeIoiPow 2 at eq
  rw [log_radius_volume F,log_radius_volume G] at eq
  have lg (t : ℝ) : -Real.log (r t) = t := by simp [r]
  have sq (t : ℝ) : (Real.sqrt (r t))^2 = r t := Real.sq_sqrt (Real.exp_pos _).le
  convert eq using 1
  · apply integral_congr_ae
    filter_upwards with t
    change b t*η t = (r t)^3*F (r t)
    dsimp only [b,F]; rw [lg]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (Real.exp_pos (-t)))]
    linear_combination ((r t)^2*angular (tokamakLaplacian u) (r t)*η t)*(sq t)
  · apply integral_congr_ae
    filter_upwards with t
    change c t*(deriv (deriv η) t-ν^2*η t) = (r t)^3*G (r t)
    dsimp only [c,G]; rw [lg]
    have p : 0 < r t := Real.exp_pos _
    field_simp [p.ne',(Real.sqrt_pos.mpr p).ne']
    linear_combination ((r t)^2*angular u (r t)*(deriv (deriv η) t-ν^2*η t))*(sq t)

#print axioms punctured_green
#print axioms spherical_weak_projection
#print axioms log_radius_volume
#print axioms weak_log_mode
end T1Projection
