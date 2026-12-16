import QSR.Release2.circle_front_linear.periodic_inputs
import QSR.Release2.circle_front_linear.physical_time_coefficients
import QSR.Release2.circle_front_linear.magnetic_time_bridge

noncomputable section
namespace QSR.MagneticWiener.PeriodicFields
open QSR.MagneticWiener UnitAddTorus Complex Filter Set
open scoped ContDiff Topology
variable (d : PeriodicFields)

private def family (f : SpaceTime → ℂ) (sf : ContDiff ℝ ∞ f)
    (pf : ∀ t, SpatialPeriodic (fun x => f (t,x))) : SmoothFamily where
  val q := f (q.1,(physicalPoint_onto q.2).choose)
  smooth := by
    have eqn : (fun z : SpaceTime => f (z.1,(physicalPoint_onto (physicalPoint z.2)).choose))=f :=
      funext fun z => pf z.1 _ z.2 (physicalPoint_onto _).choose_spec
    simpa only [eqn] using sf

private theorem family_at (f : SpaceTime → ℂ) (sf : ContDiff ℝ ∞ f)
    (pf : ∀ t, SpatialPeriodic (fun x => f (t,x))) (t : ℝ) (x : PhysicalSpace) :
    (family f sf pf).slice t (physicalPoint x)=f (t,x) := pf _ _ _ (physicalPoint_onto _).choose_spec

private def pos (i : Fin 3) := family (fun z => ((d.η z i-z.2 i : ℝ):ℂ))
  (Complex.ofRealCLM.contDiff.comp (((contDiff_apply ℝ ℝ i).comp d.flow.smooth).sub
    ((contDiff_apply ℝ ℝ i).comp contDiff_snd)))
  (fun t x y h => congrArg Complex.ofReal (congrFun (d.shift t x y h) i))

private def mag (i : Fin 3) := family (fun z => ((d.B (d.η z) i:ℝ):ℂ))
  (Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ i).comp (d.sB.comp d.flow.smooth)))
  (fun t _ _ h => congrArg Complex.ofReal (congrFun (d.pB _ _ (d.image_fibres t h)) i))

private def cutoff := descend (Complex.ofRealCLM.continuous.comp d.sf.continuous)
  (fun x y h => congrArg Complex.ofReal (d.pf x y h))

private def cur (i : Fin 3) := descend (Complex.ofRealCLM.continuous.comp
  ((continuous_apply i).comp d.sJ.continuous))
  (fun x y h => congrArg Complex.ofReal (congrFun (d.pJ x y h) i))

private theorem reg_cutoff : PhysicalRegular 12 d.cutoff := descend_regular
  (Complex.ofRealCLM.contDiff.comp (d.sf.of_le (by norm_cast))) _

private theorem reg_cur (i : Fin 3) : PhysicalRegular 12 (d.cur i) := descend_regular
  (Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ i).comp (d.sJ.of_le (by norm_cast)))) _

private theorem pos_at (i : Fin 3) (t : ℝ) (x : PhysicalSpace) :
    (d.pos i).slice t (physicalPoint x)=((d.η (t,x) i-x i:ℝ):ℂ) := family_at .. 
private theorem mag_at (i : Fin 3) (t : ℝ) (x : PhysicalSpace) :
    (d.mag i).slice t (physicalPoint x)=(d.B (d.η (t,x)) i:ℂ) := family_at ..

private theorem encoded_at (h : SmoothFamily) (t : ℝ) (p : Torus) :
    highValue p (h.encoded t)=h.slice t p := encodePhysical_evaluate .. 

private def traceData : MagneticTraceData d.cutoff (fun t i => (d.pos i).slice t) where
  encodedCutoff := encodePhysical d.cutoff d.reg_cutoff
  cutoff_coeff k := encodePhysical_coefficient _ _ k
  v t i := (d.pos i).encoded t
  v0 := by
    funext i
    apply evaluation_injective weight_one_le
    intro p
    obtain ⟨x,rfl⟩ := physicalPoint_onto p
    simp only [encoded_at, pos_at, d.flow.initial, sub_self, Complex.ofReal_zero, Pi.zero_apply, map_zero]
  vCoefficients := Eventually.of_forall fun _ _ k => encodePhysical_coefficient _ _ k
  differentiable := Eventually.of_forall fun t => (hasDerivAt_pi.mpr
    (fun i => (d.pos i).encoded_hasDerivAt t)).differentiableAt
  magnetic t i := (d.mag i).slice t
  B t i := (d.mag i).encoded t
  fieldCoefficients := Eventually.of_forall fun _ _ k => encodePhysical_coefficient _ _ k
  velocity := Eventually.of_forall fun t i p => by
    obtain ⟨x,rfl⟩ := physicalPoint_onto p
    simp_rw [pos_at,mag_at]
    change HasDerivAt _ (descend _ _ (physicalPoint x) * _) t
    rw [descend_value]
    have actual := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (((ContinuousLinearMap.proj (R := ℝ) i : PhysicalSpace →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (d.label_velocity t x)).sub_const (x i)))
    simpa [Function.comp_def] using actual

private theorem actual_coefficients_analytic : AnalyticAt ℝ d.traceData.v 0 := by
  let h := d.traceData
  let current := fun i => unweight (encodePhysical (d.cur i) (d.reg_cur i))
  let mean := meanMode (physicalMean d.B)
  have lift : Tendsto h.v (𝓝 0) (𝓝 0) := by
    rw [← h.v0]
    exact h.differentiable.self_of_nhds.continuousAt
  have small := lift.eventually local_matrix_invertibility
  have recovered : ∀ᶠ t in 𝓝 0, h.B t=matrixField mean current (h.v t) := by
    filter_upwards [small] with t sm
    have vj (y : PhysicalSpace) (i : Fin 3) : highValue (physicalPoint y) (h.v t i)=
        ((d.η (t,y) i-y i:ℝ):ℂ) := (encoded_at ..).trans (d.pos_at i t y)
    have Bj (y : PhysicalSpace) (i : Fin 3) : highValue (physicalPoint y) (h.B t i)=
        (d.B (d.η (t,y)) i:ℂ) := (encoded_at ..).trans (d.mag_at i t y)
    have Jj (y : PhysicalSpace) (i : Fin 3) : lowValue (physicalPoint y) (current i)=(d.J y i:ℂ) := by
      rw [show current i=unweight (encodePhysical (d.cur i) (d.reg_cur i)) from rfl, unweight_value,
        encodePhysical_evaluate]; exact descend_value .. 
    have euclid := recover_euclidean_pullback (fun y => d.η (t,y)) d.B d.J
      ((d.flow.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      (d.sB.differentiable (by simp)) (h.v t) (h.B t) current vj Bj Jj
      (fun y => d.divB _) (d.pushed_current t) sm.1 sm.2
    rwa [actual_flow_preserves_physicalMean d.flow (d.sf.smul d.sB) d.periodic_generator d.divY
      d.B d.sB d.pB t] at euclid
  have ode := h.actual_velocity.and recovered
  have ana : AnalyticAt ℝ h.v 0 := QSR.HolomorphicFlow.real_time_analytic
    (((multiplyCutoff h.encodedCutoff).analyticAt _).comp (matrix_reconstruction_analytic mean current).2.2.2)
    h.v0 (ode.mono fun t q => by simpa only [q.2] using q.1)
  exact ana

/-- A smooth Euclidean periodic div--curl flow has real-analytic trajectories
at zero, proved from the physical equations with no supplied Fourier or analytic data. -/
theorem analytic_at_zero (x : PhysicalSpace) : AnalyticAt ℝ (fun t => d.η (t,x)) 0 := by
  let h := d.traceData
  have ana := d.actual_coefficients_analytic
  apply analyticAt_pi_iff.mpr
  intro i
  have e := h.periodic_displacement_of_coefficients ana (physicalPoint x) i
  change AnalyticAt ℝ (fun t => (d.pos i).slice t (physicalPoint x)) 0 at e
  simp_rw [pos_at] at e
  have realD := (Complex.reCLM.analyticAt _).comp e
  convert realD.add (analyticAt_const (v := x i)) using 1
  ext t
  simp

/-- Any actual magnetic orbit is analytic near a label with nonzero cutoff.
No regularity in magnetic time is assumed. -/
theorem orbit_analytic_of_cutoff {γ : ℝ → PhysicalSpace} {t₀ : ℝ}
    (nonzero : d.f (γ t₀)≠0) (ode : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (d.B (γ t)) t) :
    AnalyticAt ℝ γ t₀ := by
  let x := γ t₀
  apply d.traceData.magnetic_orbit_of_coefficients d.actual_coefficients_analytic (physicalPoint x)
    (descend_value ..) nonzero d.B γ t₀ (d.sB.contDiffAt.of_le (by norm_cast)) ode
  apply Eventually.of_forall
  intro t i
  change ((d.mag i).slice t (physicalPoint x)).re=d.B _ i
  rw [mag_at,Complex.ofReal_re]
  congr 2
  ext j
  change d.η (t,x) j=x j+((d.pos j).slice t (physicalPoint x)).re
  rw [pos_at,Complex.ofReal_re]
  ring

#print axioms orbit_analytic_of_cutoff
#print axioms analytic_at_zero
end QSR.MagneticWiener.PeriodicFields
