import Chart
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.RealDeriv
import QSR.Release2.circle_front_linear.holomorphic_flow

/-! Analyticity of the scalar shear through the actual Riccati equation.
Only a one-variable germ of the forcing is complexified. -/
noncomputable section
namespace QSR.Integration
open QSR.LocalJet QSR.Target QSR.AxisData Set Filter FormalMultilinearSeries
open scoped Topology

theorem complex_germ {f : ℝ → ℝ} {s : ℝ} (h : AnalyticAt ℝ f s) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (s:ℂ) ∧ ∀ᶠ (t : ℝ) in 𝓝 s, F (t:ℂ) = (f t : ℂ) := by
  obtain ⟨p,hp⟩ := h
  let a : ℕ → ℂ := fun n => (p.coeff n : ℂ)
  let F : ℂ → ℂ := fun z => ∑' n : ℕ, (z-(s:ℂ))^n * a n
  refine ⟨F,⟨ofScalars ℂ a,hasFPowerSeriesAt_iff'.mpr ?_⟩,?_⟩
  · have near : Tendsto (fun z : ℂ => ‖z-(s:ℂ)‖) (𝓝 (s:ℂ)) (𝓝 0) := by
      simpa [ContinuousAt] using (show ContinuousAt (fun z : ℂ => ‖z-(s:ℂ)‖) (s:ℂ) from
        (continuousAt_id.sub continuousAt_const).norm)
    filter_upwards [near.eventually (hasFPowerSeriesAt_iff.mp hp)] with z hz
    simp only [coeff_ofScalars, smul_eq_mul]
    apply Summable.hasSum
    apply Summable.of_norm
    simpa [a,smul_eq_mul,norm_mul,norm_pow] using hz.summable.norm
  · filter_upwards [hasFPowerSeriesAt_iff'.mp hp] with t ht
    have h' := Complex.hasSum_ofReal.mpr ht
    simpa [F,a,smul_eq_mul] using h'.tsum_eq

theorem riccati_analytic {f W : ℝ → ℝ} {s : ℝ} (h : AnalyticAt ℝ f s)
    (ode : ∀ᶠ t in 𝓝 s, HasDerivAt W (f t - W t ^ 2) t) : AnalyticAt ℝ W s := by
  obtain ⟨F,a,germ⟩ := complex_germ h
  let z : ℝ → ℂ × ℂ := fun t => ((t:ℂ),(W t:ℂ))
  let G : ℂ × ℂ → ℂ × ℂ := fun p => (1,F p.1 - p.2^2)
  have hol : AnalyticAt ℂ G (z s) := by
    have fst : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (z s) :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
    have snd : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (z s) :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
    exact analyticAt_const.prod ((a.comp (f:=fun p : ℂ × ℂ => p.1) (x:=z s) fst).sub (snd.pow 2))
  have sys : ∀ᶠ t in 𝓝 s, HasDerivAt z (G (z t)) t := by
    filter_upwards [ode,germ] with t ht he
    simpa [z,G,he] using (hasDerivAt_id' t).ofReal_comp.prodMk ht.ofReal_comp
  have an := QSR.HolomorphicFlow.real_time_analytic_at hol sys
  have result := Complex.reCLM.analyticAt (z s).2 |>.comp (x:=s) (f:=fun t => (z t).2)
    (((ContinuousLinearMap.snd ℝ ℂ ℂ).analyticAt (z s)).comp (x:=s) (f:=z) an)
  simpa [Function.comp_def,z] using result

namespace Mark
variable {Ω : Set V} {B : Target.Field} {ψ : Scalar} (m : Mark Ω B ψ)

theorem analytic_w {s : ℝ} (hs : s ∈ m.interval) :
    AnalyticAt ℝ (w B m.a ∘ m.path) s := by
  let k := curvature B ∘ m.path
  let T := magneticAxisTorsion B ∘ m.path
  let f := fun t => -m.a*m.b + m.a*(m.lam-2*T t)/(k t)^2 - m.a^2/(k t)^4
  obtain ⟨_,ak,atn⟩ := (m.unit _ hs).analytic
  have kn : k s ≠ 0 := (m.unit _ hs).positive.ne'
  have an : AnalyticAt ℝ f s := by
    exact (analyticAt_const.add ((analyticAt_const.mul
      (analyticAt_const.sub (analyticAt_const.mul atn))).div (ak.pow 2) (pow_ne_zero 2 kn))).sub
      (analyticAt_const.div (ak.pow 4) (pow_ne_zero 4 kn))
  apply riccati_analytic an
  filter_upwards [m.isOpen_interval.mem_nhds hs] with t ht
  convert (m.unit t ht).riccati using 1
  simp only [rhs,f,k,T,Function.comp_apply,path]
  ring

theorem analytic_S {s : ℝ} (hs : s ∈ m.interval) :
    AnalyticAt ℝ (magneticAxisShear B ∘ m.path) s := by
  apply ((analyticAt_const (v:=m.a⁻¹)).mul (m.analytic_w hs)).congr
  exact Eventually.of_forall fun t => by simp [w,← mul_assoc,m.a_ne]
end Mark
end QSR.Integration
