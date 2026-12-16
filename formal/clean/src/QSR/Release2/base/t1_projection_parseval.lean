import QSR.Release2.base.t1_projection_green
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Recovery of the physical three-dimensional squared norm from bounds for
actual homogeneous harmonic polynomial projections. -/
noncomputable section
namespace T1Projection
open QSR.LocalJet QSR.Target Set Metric MeasureTheory Filter MvPolynomial Finset
open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff
open private harmonicDegreeSpan lapPoly angular_continuous polar_integrable polar_length from QSR.TokamakSphericalEnergy

private abbrev Poly := MvPolynomial (Fin 3) ℝ
private abbrev sph := TokamakUnitSphere
private abbrev sphereLp : C(sph,ℝ) →L[ℝ] TokamakAngularL2 := ContinuousMap.toLp 2 tokamakSphereMeasure ℝ
private def evalL : Poly →ₗ[ℝ] TokamakAngularL2 := sphereLp.toLinearMap.comp tokamakSpherePolynomial.toLinearMap

private def polys (n : ℕ) : Submodule ℝ Poly where
  carrier := {P | P.IsHomogeneous n ∧ (∑ i : Fin 3, pderiv i (pderiv i P)) = 0}
  zero_mem' := ⟨(homogeneousSubmodule (Fin 3) ℝ n).zero_mem,by simp⟩
  add_mem' := by
    intro p q hp hq
    exact ⟨hp.1.add hq.1,by simp only [map_add,Finset.sum_add_distrib,hp.2,hq.2,add_zero]⟩
  smul_mem' := by
    intro c p hp
    refine ⟨(homogeneousSubmodule (Fin 3) ℝ n).smul_mem c hp.1,?_⟩
    rw [MvPolynomial.smul_eq_C_mul]
    simp only [pderiv_mul,pderiv_C,zero_mul,zero_add,← mul_sum,hp.2,mul_zero]

private theorem raw_eq (n : ℕ) : harmonicDegreeSpan n = (polys n).map evalL := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨P,hp,lap,rfl⟩
    exact ⟨P,⟨hp,lap⟩,rfl⟩
  · rintro f ⟨P,mem,rfl⟩
    exact Submodule.subset_span ⟨P,mem.1,mem.2,rfl⟩

private instance finiteRaw (n : ℕ) : FiniteDimensional ℝ (harmonicDegreeSpan n) := by
  let i := Submodule.inclusion (p := polys n) (p' := restrictTotalDegree (Fin 3) ℝ n)
    (fun p hp => (mem_restrictTotalDegree _ _ _).mpr hp.1.totalDegree_le)
  letI : FiniteDimensional ℝ (polys n) := FiniteDimensional.of_injective i (Submodule.inclusion_injective _)
  rw [raw_eq]
  rw [← LinearMap.range_domRestrict]
  infer_instance

private theorem degree_eq (n : ℕ) : tokamakHarmonicDegree n = harmonicDegreeSpan n :=
  (harmonicDegreeSpan n).closed_of_finiteDimensional.submodule_topologicalClosure_eq

private instance finiteDegree (n : ℕ) : FiniteDimensional ℝ (tokamakHarmonicDegree n) := by
  rw [degree_eq]; infer_instance

private abbrev idx (n : ℕ) := Fin (Module.finrank ℝ (tokamakHarmonicDegree n))
private def B (n : ℕ) := stdOrthonormalBasis ℝ (tokamakHarmonicDegree n)

private theorem represent (n : ℕ) (j : idx n) :
    ∃ P : Poly, P ∈ polys n ∧ evalL P = ((B n j : tokamakHarmonicDegree n) : TokamakAngularL2) := by
  exact ((degree_eq n).trans (raw_eq n)).le (B n j).property

private noncomputable def poly (n : ℕ) (j : idx n) := Classical.choose (represent n j)
private theorem poly_prop (n : ℕ) (j : idx n) : poly n j ∈ polys n ∧
    evalL (poly n j) = ((B n j : tokamakHarmonicDegree n) : TokamakAngularL2) := Classical.choose_spec (represent n j)

/-- The canonical spaces of fixed degree are finite dimensional and have
orthonormal bases consisting of restrictions of actual harmonic polynomials. -/
theorem harmonic_degree_polynomial_basis (n : ℕ) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ (tokamakHarmonicDegree n))) ℝ (tokamakHarmonicDegree n))
      (p : Fin (Module.finrank ℝ (tokamakHarmonicDegree n)) → Poly),
      ∀ j, (p j).IsHomogeneous n ∧ (∑ i : Fin 3, pderiv i (pderiv i (p j))) = 0 ∧
        sphereLp (tokamakSpherePolynomial (p j)) = ((b j : tokamakHarmonicDegree n) : TokamakAngularL2) :=
  ⟨B n,poly n,fun j => ⟨(poly_prop n j).1.1,(poly_prop n j).1.2,(poly_prop n j).2⟩⟩

private theorem coeff_energy (f : C(sph,ℝ)) :
    HasSum (fun n : ℕ => ∑ j : idx n, (∫ θ, f θ*tokamakAngularField (poly n j) θ ∂tokamakSphereMeasure)^2)
      (∫ θ, (f θ)^2 ∂tokamakSphereMeasure) := by
  let T := tokamak_harmonic_hilbert_sum.linearIsometryEquiv
  let v := sphereLp f
  have h := (tokamak_spherical_parseval v).2
  have coord (n : ℕ) (j : idx n) :
      ⟪B n j,T v n⟫_ℝ = ∫ θ, f θ*tokamakAngularField (poly n j) θ ∂tokamakSphereMeasure := by
    have single := tokamak_harmonic_hilbert_sum.linearIsometryEquiv_symm_apply_single (B n j)
    have m := T.symm.inner_map_map (lp.single 2 n (B n j)) (T v)
    rw [T.symm_apply_apply] at m
    rw [← lp.inner_single_left (𝕜 := ℝ) n (B n j) (T v),← m]
    change ⟪tokamak_harmonic_hilbert_sum.linearIsometryEquiv.symm (lp.single 2 n (B n j)),v⟫_ℝ = _
    rw [single]
    change ⟪((B n j : tokamakHarmonicDegree n) : TokamakAngularL2),v⟫_ℝ = _
    rw [← (poly_prop n j).2]
    simpa [evalL,v,tokamakSpherePolynomial] using ContinuousMap.inner_toLp tokamakSphereMeasure (tokamakSpherePolynomial (poly n j)) f
  have block (n : ℕ) : ‖T v n‖^2 = ∑ j : idx n, (∫ θ, f θ*tokamakAngularField (poly n j) θ ∂tokamakSphereMeasure)^2 := by
    rw [← (B n).sum_sq_norm_inner (T v n)]
    simp only [coord, Real.norm_eq_abs,sq_abs]
  have total : ‖v‖^2 = ∫ θ, (f θ)^2 ∂tokamakSphereMeasure := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v,ContinuousMap.inner_toLp,RCLike.conj_to_real,pow_two] 
  convert h using 1
  · exact funext fun n => (block n).symm
  · exact total.symm

private def ray (t : ℝ) (θ : sph) : V := Real.exp (-t) • tokamakSpherePoint θ
private theorem ray_length (t : ℝ) (θ : sph) : cartLength (ray t θ) = Real.exp (-t) :=
  polar_length θ ⟨_,Real.exp_pos _⟩
private theorem ray_cont : Continuous ray.uncurry :=
  (Real.continuous_exp.comp continuous_fst.neg).smul
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous.comp continuous_subtype_val).comp continuous_snd)

private def projected (u : Scalar) (P : Poly) (t : ℝ) := ∫ θ, u (ray t θ)*tokamakAngularField P θ ∂tokamakSphereMeasure
private def radialEnergy (a : ℝ → ℝ) (u : Scalar) (t : ℝ) := ∫ θ, (a t*u (ray t θ))^2 ∂tokamakSphereMeasure

private theorem cont_sphere_integral {g : ℝ → sph → ℝ} (c : Continuous g.uncurry) :
    Continuous (fun t => ∫ θ, g t θ ∂tokamakSphereMeasure) := by
  apply continuous_iff_continuousOn_univ.mpr
  exact continuousOn_integral_of_compact_support (k := (univ : Set sph)) isCompact_univ c.continuousOn
    (by intro p x hp hx; exact (hx (mem_univ _)).elim)

private theorem proj_cont {f : Scalar} (sf : Continuous f) (P : Poly) : Continuous (projected f P) :=
  cont_sphere_integral ((sf.comp ray_cont).mul ((angular_continuous _).comp continuous_snd))
private theorem energy_cont {f : Scalar} (sf : Continuous f) {a : ℝ → ℝ} (sa : Continuous a) :
    Continuous (radialEnergy a f) := cont_sphere_integral (((sa.comp continuous_fst).mul (sf.comp ray_cont)).pow 2)

private theorem sum_proj (f : Scalar) (sf : Continuous f) (a : ℝ → ℝ) (t : ℝ) :
    HasSum (fun n : ℕ => ∑ j : idx n, (a t*projected f (poly n j) t)^2) (radialEnergy a f t) := by
  have sec : Continuous (ray t) := (continuous_const (y := Real.exp (-t))).smul
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous.comp continuous_subtype_val)
  let v : C(sph,ℝ) := ⟨fun θ => a t*f (ray t θ),continuous_const.mul (sf.comp sec)⟩
  have eqn (n : ℕ) (j : idx n) : (∫ θ, v θ*tokamakAngularField (poly n j) θ ∂tokamakSphereMeasure) =
      a t*projected f (poly n j) t := by
    unfold projected
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with θ
    exact mul_assoc _ _ _
  simpa only [eqn] using coeff_energy v

private theorem clock_ct {v : V} (h : 0<cartLength v) :
    ContinuousAt (fun x : V => -Real.log (cartLength x)) v := by
  have ct : Continuous cartLength := Real.continuous_sqrt.comp ((dotCLM.continuous.comp continuous_id).clm_apply continuous_id)
  exact (ct.continuousAt.log h.ne').neg

private theorem log_support {f : Scalar} (cf : HasCompactSupport f) (away : ∀ x ∈ tsupport f, 0<cartLength x) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ t ∉ K, ∀ θ : sph, f (ray t θ) = 0 := by
  let K := (fun x : V => -Real.log (cartLength x)) '' tsupport f
  have c : IsCompact K := cf.image_of_continuousOn (fun x hx => (clock_ct (away x hx)).continuousWithinAt)
  refine ⟨K,c,?_⟩
  intro t ht θ
  by_contra nz
  exact ht ⟨ray t θ,subset_tsupport _ nz,by simp [ray_length]⟩

private theorem integral_blocks {f : Scalar} (sf : Continuous f) (cf : HasCompactSupport f)
    (away : ∀ x ∈ tsupport f, 0<cartLength x) {a : ℝ → ℝ} (sa : Continuous a) :
    HasSum (fun n : ℕ => ∑ j : idx n, ∫ t, (a t*projected f (poly n j) t)^2)
      (∫ t, radialEnergy a f t) := by
  obtain ⟨K,hK,out⟩ := log_support cf away
  let term := fun n (j : idx n) (t : ℝ) => (a t*projected f (poly n j) t)^2
  let block := fun n (t : ℝ) => ∑ j : idx n, term n j t
  have sc (n : ℕ) (j : idx n) : Continuous (term n j) := (sa.mul (proj_cont sf _)).pow 2
  have tz (n : ℕ) (j : idx n) {t : ℝ} (h : t ∉ K) : term n j t = 0 := by simp [term,projected,out t h]
  have integrable (n : ℕ) (j : idx n) : Integrable (term n j) :=
    (sc n j).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
      (fun t ht => not_not.mp (fun h => ht (tz n j h))))
  have ce : Integrable (radialEnergy a f) := (energy_cont sf sa).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK (fun t ht => not_not.mp fun h =>
      ht (by simp [radialEnergy,out t h])))
  have cont (n : ℕ) : Continuous (block n) := continuous_finset_sum _ fun j _ => sc n j
  have hs (t : ℝ) : HasSum (fun n => block n t) (radialEnergy a f t) := sum_proj f sf a t
  have he : (fun t => ∑' n, block n t) = radialEnergy a f := funext fun t => (hs t).tsum_eq
  have bound (n : ℕ) (t : ℝ) : 0 ≤ block n t := sum_nonneg fun _ _ => sq_nonneg _
  have total := hasSum_integral_of_dominated_convergence block (fun n => (cont n).aestronglyMeasurable)
    (fun n => ae_of_all _ fun t => (Real.norm_of_nonneg (bound n t)).le)
    (ae_of_all _ fun t => (hs t).summable) (he ▸ ce) (ae_of_all _ hs)
  convert total using 1
  exact funext fun n => (integral_finset_sum univ (fun j _ => integrable n j)).symm

private def physical (a : ℝ → ℝ) (u : Scalar) (x : V) :=
  ((a (-Real.log (cartLength x))*u x)^2)/(cartLength x)^3

/-- The logarithmic coefficient energy is transported back to the actual
physical Cartesian volume. The radial cubed Jacobian cancels exactly. -/
theorem log_energy_physical {f : Scalar} (sf : Continuous f) (cf : HasCompactSupport f)
    (away : ∀ x ∈ tsupport f, 0<cartLength x) {a : ℝ → ℝ} (sa : Continuous a) :
    (∫ t : ℝ, ∫ θ, (a t * f (Real.exp (-t) • tokamakSpherePoint θ))^2 ∂tokamakSphereMeasure) =
      ∫ x : V, (a (-Real.log (cartLength x))*f x)^2 / cartLength x^3 := by
  have lc : Continuous cartLength := Real.continuous_sqrt.comp ((dotCLM.continuous.comp continuous_id).clm_apply continuous_id)
  have c : Continuous (physical a f) := continuous_iff_continuousAt.mpr fun x => by
    by_cases m : x ∈ tsupport f
    · exact (((sa.continuousAt.comp (clock_ct (away _ m))).mul sf.continuousAt).pow 2).div (lc.continuousAt.pow 3) (pow_ne_zero _ (away _ m).ne')
    · apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp m] with z hz
      simp [physical,hz]
  have integr : Integrable (physical a f) := c.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact cf
    (fun x hx => not_not.mp fun h => hx (by simp [physical,image_eq_zero_of_nmem_tsupport h])))
  change _ = ∫ x, physical a f x
  rw [tokamak_polar_volume,integral_prod_symm _ (polar_integrable integr)]
  let g := fun r : ℝ => ∫ θ, physical a f (r • tokamakSpherePoint θ) ∂tokamakSphereMeasure
  rw [log_radius_volume g]
  apply integral_congr_ae
  filter_upwards with t
  change _ = (Real.exp (-t))^3 * ∫ θ, physical a f (ray t θ) ∂tokamakSphereMeasure
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with θ
  simp only [physical,ray_length,Real.log_exp,neg_neg]
  field_simp [(Real.exp_pos (-t)).ne']
  rfl

/-- No angular expansion is assumed on the Cartesian tests: it suffices to
supply the scalar radial comparison for each actual homogeneous harmonic
polynomial separately. Both conclusion integrals use physical Lebesgue volume. -/
theorem physical_of_harmonic_radial_bounds {f g : Scalar}
    (sf : Continuous f) (sg : Continuous g) (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (af : ∀ x ∈ tsupport f, 0<cartLength x) (ag : ∀ x ∈ tsupport g, 0<cartLength x)
    {a b : ℝ → ℝ} (sa : Continuous a) (sb : Continuous b)
    (mode : ∀ (n : ℕ) (P : MvPolynomial (Fin 3) ℝ), P.IsHomogeneous n →
      (∑ i : Fin 3, pderiv i (pderiv i P)) = 0 →
      (∫ t : ℝ, (a t * ∫ θ, f (Real.exp (-t) • tokamakSpherePoint θ) * tokamakAngularField P θ ∂tokamakSphereMeasure)^2) ≤
        ∫ t : ℝ, (b t * ∫ θ, g (Real.exp (-t) • tokamakSpherePoint θ) * tokamakAngularField P θ ∂tokamakSphereMeasure)^2) :
    (∫ x : V, (a (-Real.log (cartLength x))*f x)^2/cartLength x^3) ≤
      ∫ x : V, (b (-Real.log (cartLength x))*g x)^2/cartLength x^3 := by
  rw [← log_energy_physical sf cf af sa,← log_energy_physical sg cg ag sb]
  apply hasSum_le _ (integral_blocks sf cf af sa) (integral_blocks sg cg ag sb)
  intro n
  apply sum_le_sum
  intro j _
  exact mode n (poly n j) (poly_prop n j).1.1 (poly_prop n j).1.2

/-- Physical raised zeroth-order gain for an arbitrary original Cartesian
test. The hypothesis is exactly the integrated scalar estimate in logarithmic
radius for each actual polynomial, before inserting any angular expansion. -/
theorem shifted_physical_laplacian_of_modes {u : Scalar} (su : ContDiff ℝ ∞ u)
    (cu : HasCompactSupport u) (away : ∀ x ∈ tsupport u, 0 < x ⬝ᵥ x)
    {H p h : ℝ → ℝ} (sH : Continuous H) (sp : Continuous p) (sh : Continuous h) (pos : ∀ t, 0≤1+h t)
    (mode : ∀ (n : ℕ) (P : MvPolynomial (Fin 3) ℝ), P.IsHomogeneous n →
      (∑ i : Fin 3, pderiv i (pderiv i P)) = 0 →
      let r := fun t : ℝ => Real.exp (-t)
      let angular := fun (f : Scalar) (s : ℝ) =>
        ∫ θ, f (s • tokamakSpherePoint θ)*tokamakAngularField P θ ∂tokamakSphereMeasure
      (∫ t : ℝ, (1+h t)*(p t)^2*(Real.exp (H t+t)*Real.sqrt (r t)*angular u (r t))^2/16) ≤
        ∫ t : ℝ, (Real.exp (H t+t)*(r t)^2*Real.sqrt (r t)*angular (tokamakLaplacian u) (r t))^2) :
    let t := fun x : V => -Real.log (cartLength x)
    (∫ x : V, (1+h (t x))*(p (t x))^2*(Real.exp (H (t x))*u x)^2/(16*(cartLength x)^4)) ≤
      ∫ x : V, (Real.exp (H (t x))*tokamakLaplacian u x)^2 := by
  intro t
  let r := fun s : ℝ => Real.exp (-s)
  let a := fun s : ℝ => Real.exp (H s+s)*Real.sqrt (r s)*p s*Real.sqrt (1+h s)/4
  let b := fun s : ℝ => Real.exp (H s+s)*(r s)^2*Real.sqrt (r s)
  have sr : Continuous r := Real.continuous_exp.comp continuous_neg
  have sa : Continuous a := ((((sH.add continuous_id).rexp.mul sr.sqrt).mul sp).mul
    (continuous_const.add sh).sqrt).div_const _
  have sb : Continuous b := (((sH.add continuous_id).rexp.mul (sr.pow 2)).mul sr.sqrt)
  have lengthPos : ∀ x ∈ tsupport u, 0<cartLength x := fun x hx => Real.sqrt_pos.mpr (away x hx)
  have lapZero {x : V} (out : x ∉ tsupport u) : tokamakLaplacian u x = 0 := by
    have z := not_mem_tsupport_iff_eventuallyEq.mp out
    have d : fderiv ℝ u =ᶠ[𝓝 x] 0 := by simpa using z.fderiv (𝕜 := ℝ)
    have dd := d.fderiv_eq (𝕜 := ℝ)
    simp [tokamakLaplacian,dd]
  have sub : tsupport (tokamakLaplacian u) ⊆ tsupport u :=
    closure_minimal (fun x hx => not_not.mp (fun h => hx (lapZero h))) (isClosed_tsupport _)
  have cg : HasCompactSupport (tokamakLaplacian u) := cu.of_isClosed_subset (isClosed_tsupport _) sub
  have sg : Continuous (tokamakLaplacian u) := continuous_iff_continuousAt.mpr fun x => by
    change ContinuousAt (fun y => ∑ i : Fin 3, fderiv ℝ (fderiv ℝ u) y (basisVec i) (basisVec i)) x
    have f (i : Fin 3) : ContinuousAt (fun y => fderiv ℝ (fderiv ℝ u) y (basisVec i) (basisVec i)) x :=
      (su.contDiffAt.fderiv_right (m := ∞) (by simp) |>.fderiv_right (m := ∞) (by simp)
        |>.clm_apply (contDiffAt_const (c := basisVec i)) |>.clm_apply contDiffAt_const).continuousAt
    simpa only [Fin.sum_univ_three] using ((f 0).add (f 1)).add (f 2)
  have step := physical_of_harmonic_radial_bounds su.continuous sg cu cg lengthPos
    (fun x hx => lengthPos x (sub hx)) sa sb (fun n P hom harm => by
      have m := mode n P hom harm
      convert m using 1
      apply integral_congr_ae
      filter_upwards with s
      dsimp only [a,r]
      ring_nf
      rw [Real.sq_sqrt (pos s)]
      ring)
  have normEq (x : V) (hp : 0<cartLength x) : r (t x) = cartLength x := by simp [r,t,Real.exp_log hp]
  have ex {x : V} (hp : 0<cartLength x) : Real.exp (H (t x)+t x) = Real.exp (H (t x))/(cartLength x) := by
    rw [Real.exp_add]
    simp only [t,Real.exp_neg,Real.exp_log hp,div_eq_mul_inv]
  convert step using 1
  · apply integral_congr_ae
    filter_upwards with x
    by_cases hp : 0<cartLength x
    · dsimp only [a]
      rw [ex hp,normEq x hp]
      field_simp [hp.ne']
      ring_nf
      rw [Real.sq_sqrt hp.le,Real.sq_sqrt (pos (t x))]
      ring
    · have z := image_eq_zero_of_nmem_tsupport (fun m => hp (lengthPos x m))
      simp [z]
  · apply integral_congr_ae
    filter_upwards with x
    by_cases hp : 0<cartLength x
    · dsimp only [b]
      rw [ex hp,normEq x hp]
      field_simp [hp.ne']
      ring_nf
      rw [Real.sq_sqrt hp.le]
      ring
    · have z := lapZero (fun m => hp (lengthPos x m))
      simp [z]

#print axioms harmonic_degree_polynomial_basis
#print axioms log_energy_physical
#print axioms physical_of_harmonic_radial_bounds
#print axioms shifted_physical_laplacian_of_modes
end T1Projection
