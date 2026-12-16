import QSR.Release2.circle_front_linear.holomorphic_flow
import QSR.Release2.circle_front_linear.wiener_evaluation
import QSR.Release2.circle_front_linear.wiener_matrix

/-! Magnetic-time regularity from real torus displacement and speed, actual
weighted Fourier coefficient families, and pulled-back div/curl/mean rows. -/
noncomputable section
namespace QSR.MagneticWiener
open UnitAddTorus Complex MeasureTheory Filter Set
open scoped Topology ContDiff
/-- Multiplication by a fixed cutoff represented in the same high-regularity norm. -/
def multiplyCutoff (f : FourierL1) : FourierVector →L[ℂ] FourierVector :=
  ContinuousLinearMap.pi fun i => (productCLM weight weight_one_le lattice_weight_bound f).comp
    (ContinuousLinearMap.proj i)

/-- Actual spatial pullback derivatives on a time slice. The variables `G j i`
are pulled gradients of the composed magnetic field components. -/
structure PulledRows (J₀ : FourierVector) (mean : Vec) (v F : FourierVector) (G : Fin 3 → FourierVector) : Prop where
  average (i : Fin 3) : F i 0 = mean i
  chain (j : Fin 3) : (1+transposeGradient v : LowEnd) (G j) = componentGradient j F
  divergence : G 0 0+G 1 1+G 2 2=0
  curl : ![G 2 1-G 1 2,G 0 2-G 2 0,G 1 0-G 0 1]=pushedCurrent v J₀

/-- Local data for a true periodic displacement. Time velocity is expressed
pointwise on the physical torus, and all spatial coefficient equalities use
mathlib's integral Fourier coefficients of the supplied continuous functions. -/
structure MagneticTraceData (f : C(Torus,ℂ)) (displacement : ℝ → Fin 3 → C(Torus,ℂ)) where
  encodedCutoff : FourierL1
  cutoff_coeff (k : Freq) : coefficient weight encodedCutoff k=mFourierCoeff f k
  v : ℝ → FourierVector
  v0 : v 0=0
  vCoefficients : ∀ᶠ t in 𝓝 0, ∀ i k, coefficient weight (v t i) k=mFourierCoeff (displacement t i) k
  differentiable : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ v t
  magnetic : ℝ → Fin 3 → C(Torus,ℂ)
  B : ℝ → FourierVector
  fieldCoefficients : ∀ᶠ t in 𝓝 0, ∀ i k, coefficient weight (B t i) k=mFourierCoeff (magnetic t i) k
  velocity : ∀ᶠ t in 𝓝 0, ∀ i p, HasDerivAt (fun s => displacement s i p) (f p * magnetic t i p) t

namespace MagneticTraceData
variable {f : C(Torus,ℂ)} {d : ℝ → Fin 3 → C(Torus,ℂ)} (h : MagneticTraceData f d)

/-- Bounded Fourier evaluation and the actual pointwise velocity determine
its coefficient-space time derivative in the full high-regularity norm. -/
theorem actual_velocity : ∀ᶠ t in 𝓝 0, HasDerivAt h.v (multiplyCutoff h.encodedCutoff (h.B t)) t := by
  filter_upwards [h.differentiable,h.vCoefficients.eventually_nhds,h.fieldCoefficients,h.velocity]
    with t df dCoeff bCoeff vel
  suffices e : deriv h.v t=multiplyCutoff h.encodedCutoff (h.B t) by rw [←e]; exact df.hasDerivAt
  funext i
  apply evaluation_injective weight_one_le
  intro p
  let view := ((evaluateCLM weight weight_one_le p).comp (ContinuousLinearMap.proj (R:=ℂ) i : FourierVector →L[ℂ] FourierL1)).restrictScalars ℝ
  have obs : (view ∘ h.v) =ᶠ[𝓝 t] (fun s => d s i p) := by
    filter_upwards [dCoeff] with s hs
    exact evaluate_true_coefficients weight_one_le (h.v s i) (d s i) (hs i) p
  have fact := ((vel i p).congr_of_eventuallyEq obs).unique (view.hasFDerivAt.comp_hasDerivAt t df.hasDerivAt)
  change evaluateCLM weight weight_one_le p (deriv h.v t i) =
    evaluateCLM weight weight_one_le p (productCLM weight weight_one_le lattice_weight_bound h.encodedCutoff (h.B t i))
  rw [evaluate_product, evaluate_true_coefficients weight_one_le _ f h.cutoff_coeff,
    evaluate_true_coefficients weight_one_le _ (h.magnetic t i) (bCoeff i)]
  exact fact.symm

/-- Every label sees the actual displacement, with real time analyticity in
each complex physical component. -/
theorem periodic_displacement_of_coefficients (analytic : AnalyticAt ℝ h.v 0) (p : Torus) (i : Fin 3) : AnalyticAt ℝ (fun t => d t i p) 0 := by
  let ev := ((evaluateCLM weight weight_one_le p).comp (ContinuousLinearMap.proj (R:=ℂ) i : FourierVector →L[ℂ] FourierL1)).restrictScalars ℝ
  apply ((ev.analyticAt _).comp analytic).congr
  filter_upwards [h.vCoefficients] with t ht
  exact evaluate_true_coefficients weight_one_le _ (d t i) (ht i) p

/-- A labelled real displacement plotted in the ordinary Euclidean coordinates. -/
def physicalPosition (x : Fin 3 → ℝ) (d : ℝ → Fin 3 → C(Torus,ℂ)) (p : Torus) (s : ℝ) : Fin 3 → ℝ :=
  fun i => x i + (d s i p).re

/-- Identification of the label with an existing magnetic orbit uses its velocity
and real ODE uniqueness. The (real) label cutoff may be any nonzero constant. -/
theorem magnetic_orbit_of_coefficients (analytic : AnalyticAt ℝ h.v 0) (p : Torus)
    {c : ℝ} (cutoff : f p=(c:ℂ)) (hc : c≠0) (Bphys : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (γ : ℝ → Fin 3 → ℝ) (t₀ : ℝ) (regular : ContDiffAt ℝ 1 Bphys (γ t₀))
    (orbit : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (Bphys (γ t)) t)
    (sample : ∀ᶠ s in 𝓝 0, ∀ i, (h.magnetic s i p).re = Bphys (physicalPosition (γ t₀) d p s) i) :
    AnalyticAt ℝ γ t₀ := by
  let P := physicalPosition (γ t₀) d p
  have ap : AnalyticAt ℝ P 0 := AnalyticAt.pi (fun i =>
    analyticAt_const.add ((Complex.reCLM.analyticAt _).comp (h.periodic_displacement_of_coefficients analytic p i)))
  have initial : P 0 = γ t₀ := by
    funext i
    have q := evaluate_true_coefficients weight_one_le _ (d 0 i) (h.vCoefficients.self_of_nhds i) p
    rw [h.v0] at q
    have z : d 0 i p=0 := by simpa using q.symm
    simp [P,physicalPosition,z]
  have derivP : ∀ᶠ s in 𝓝 0, HasDerivAt P (c • Bphys (P s)) s := by
    filter_upwards [h.velocity,sample] with s vel field
    apply hasDerivAt_pi.mpr
    intro i
    have obs := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (vel i p)).const_add (γ t₀ i)
    simpa only [P,physicalPosition,cutoff,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Pi.smul_apply,smul_eq_mul,
      field,Function.comp_def] using obs
  let tmap := fun s : ℝ => c*s+t₀
  have time : Tendsto tmap (𝓝 0) (𝓝 t₀) := by
    simpa [tmap] using ((continuous_const.mul continuous_id).add continuous_const : Continuous (fun s : ℝ => c*s+t₀)).continuousAt (x:=0).tendsto
  let Q := γ ∘ tmap
  have initQ : Q 0=γ t₀ := by simp [Q,tmap]
  have derivQ : ∀ᶠ s in 𝓝 0, HasDerivAt Q (c • Bphys (Q s)) s := by
    filter_upwards [time orbit] with s hs
    change HasDerivAt γ (Bphys (γ (tmap s))) (tmap s) at hs
    have aux : HasDerivAt tmap c s := by simpa [tmap] using (((hasDerivAt_id s).const_mul c).add_const t₀)
    exact hs.scomp s aux
  obtain ⟨L,S,inS,lip⟩ := regular.exists_lipschitzOnWith
  let scale := (ContinuousLinearMap.lsmul ℝ ℝ c : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
  have vlip : LipschitzOnWith (‖scale‖₊*L) (fun x => c • Bphys x) S := scale.lipschitz.comp_lipschitzOnWith lip
  have pS : ∀ᶠ s in 𝓝 0, P s ∈ S := ap.continuousAt (initial.symm ▸ inS)
  have qS : ∀ᶠ s in 𝓝 0, Q s ∈ S := derivQ.self_of_nhds.continuousAt (initQ.symm ▸ inS)
  have agree : P =ᶠ[𝓝 0] Q := ODE_solution_unique_of_eventually (v:=fun _ x => c • Bphys x)
    (s:=fun _ => S) (Eventually.of_forall fun _ => vlip) (derivP.and pS) (derivQ.and qS) (initial.trans initQ.symm)
  let inv := fun t : ℝ => (t-t₀)/c
  have rev : AnalyticAt ℝ inv t₀ := by
    simpa only [inv,div_eq_mul_inv] using ((analyticAt_id.sub analyticAt_const).mul (analyticAt_const (v:=c⁻¹)))
  have zero : inv t₀=0 := by simp [inv]
  have inverse (t) : tmap (inv t)=t := by dsimp [tmap,inv]; field_simp
  refine ((show AnalyticAt ℝ P (inv t₀) from zero.symm ▸ ap).comp (f:=inv) rev).congr ?_
  have limit : Tendsto inv (𝓝 t₀) (𝓝 0) := zero ▸ rev.continuousAt
  filter_upwards [limit agree] with t ht
  change P (inv t)=Q (inv t) at ht
  simpa only [Q,Function.comp_apply,inverse] using ht

end MagneticTraceData

/-- A trace accompanied by the spatial mean and pulled-back physical equations. -/
structure MagneticLiftData (f : C(Torus,ℂ)) (J₀ : FourierVector) (mean : Vec)
    (displacement : ℝ → Fin 3 → C(Torus,ℂ)) extends MagneticTraceData f displacement where
  G : ℝ → Fin 3 → FourierVector
  rows : ∀ᶠ t in 𝓝 0, PulledRows J₀ mean (v t) (B t) (G t)

namespace MagneticLiftData
variable {f : C(Torus,ℂ)} {J₀ : FourierVector} {mean : Vec} {d : ℝ → Fin 3 → C(Torus,ℂ)}
    (h : MagneticLiftData f J₀ mean d)

/-- Physical pointwise velocity, differentiated through bounded evaluation,
forces the coefficient ODE. Hodge reconstruction supplies its analytic field. -/
theorem coefficient_ode : ∀ᶠ t in 𝓝 0,
    HasDerivAt h.v (multiplyCutoff h.encodedCutoff (matrixField (meanMode mean) J₀ (h.v t))) t := by
  have cont : Tendsto h.v (𝓝 0) (𝓝 0) := h.v0 ▸ h.differentiable.self_of_nhds.continuousAt
  filter_upwards [cont local_matrix_invertibility,h.rows,h.toMagneticTraceData.actual_velocity] with t small row vel
  have mag := recover_from_pulled_gradients (h.v t) J₀ (h.B t) mean (h.G t) small.1 small.2
    row.average row.chain row.divergence row.curl
  simpa only [mag] using vel

/-- The coefficient time path is real analytic as a weighted Wiener-space
vector. Analyticity and local inversion bounds are consequences of the rows. -/
theorem coefficients_analytic : AnalyticAt ℝ h.v 0 := by
  have ha := (matrix_reconstruction_analytic (meanMode mean) J₀).2.2.2
  have rhs : AnalyticAt ℂ ((multiplyCutoff h.encodedCutoff) ∘ matrixField (meanMode mean) J₀) 0 :=
    ((multiplyCutoff h.encodedCutoff).analyticAt _).comp ha
  exact QSR.HolomorphicFlow.real_time_analytic rhs h.v0 h.coefficient_ode

include h in
/-- At each torus point the actual displacement is real analytic in time. -/
theorem periodic_displacement_analytic (p : Torus) (i : Fin 3) : AnalyticAt ℝ (fun t => d t i p) 0 :=
  h.toMagneticTraceData.periodic_displacement_of_coefficients h.coefficients_analytic p i

/-- Endpoint for an actual magnetic trajectory. The Fourier lift, ordinary
trajectory uniqueness, and pullback equations supply the time analyticity. -/
theorem magnetic_orbit_analytic (p : Torus) {c : ℝ} (cutoff : f p=(c:ℂ)) (hc : c≠0)
    (Bphys : (Fin 3 → ℝ) → Fin 3 → ℝ) (γ : ℝ → Fin 3 → ℝ) (t₀ : ℝ)
    (regular : ContDiffAt ℝ 1 Bphys (γ t₀)) (orbit : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (Bphys (γ t)) t)
    (sample : ∀ᶠ s in 𝓝 0, ∀ i, (h.magnetic s i p).re = Bphys (MagneticTraceData.physicalPosition (γ t₀) d p s) i) :
    AnalyticAt ℝ γ t₀ := h.toMagneticTraceData.magnetic_orbit_of_coefficients h.coefficients_analytic p cutoff hc
      Bphys γ t₀ regular orbit sample

end MagneticLiftData
/-- Periodic lift at one time of a specified real orbit, with its label cutoff
and actual sampled magnetic velocity. All coefficient and pullback conditions
are displayed in `MagneticLiftData` and `MagneticTraceData`. -/
structure PeriodicMagneticGerm (Bphys : (Fin 3 → ℝ) → Fin 3 → ℝ) (γ : ℝ → Fin 3 → ℝ) (t₀ : ℝ) where
  f : C(Torus,ℂ)
  J₀ : FourierVector
  mean : Vec
  d : ℝ → Fin 3 → C(Torus,ℂ)
  lift : MagneticLiftData f J₀ mean d
  label : Torus
  c : ℝ
  cutoff : f label=(c:ℂ)
  nonzero : c≠0
  sample : ∀ᶠ s in 𝓝 0, ∀ i, (lift.magnetic s i label).re = Bphys (MagneticTraceData.physicalPosition (γ t₀) d label s) i

/-- A local Fourier lift at each time yields exactly the full-time position
hypothesis consumed by the original magnetic-strength and curvature lemmas. -/
theorem analytic_position_of_periodic_germs (Bphys : (Fin 3 → ℝ) → Fin 3 → ℝ) (γ : ℝ → Fin 3 → ℝ)
    (regular : ∀ t, ContDiffAt ℝ 1 Bphys (γ t)) (orbit : ∀ t, HasDerivAt γ (Bphys (γ t)) t)
    (charts : ∀ t, Nonempty (PeriodicMagneticGerm Bphys γ t)) : AnalyticOnNhd ℝ γ univ := by
  intro t _
  obtain ⟨g⟩ := charts t
  exact g.lift.magnetic_orbit_analytic g.label g.cutoff g.nonzero Bphys γ t (regular t)
    (Eventually.of_forall orbit) g.sample

end QSR.MagneticWiener
