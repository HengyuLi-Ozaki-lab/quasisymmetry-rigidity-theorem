import QSR.RotationCurrent
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! Arbitrary scalar pressure profiles at critical points of the flux. -/
noncomputable section
namespace QSR.AxisPressure
open Set Filter Matrix QSR.LocalJet QSR.Target
open scoped Topology ContDiff

private theorem monotone_deriv_nonnegative {f : ℝ → ℝ} {U : Set ℝ} {t : ℝ}
    (hU : U ∈ 𝓝 t) (hf : MonotoneOn f U) : 0 ≤ deriv f t := by
  by_cases hd : DifferentiableAt ℝ f t
  · apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
      (nhdsGT_le_nhdsNE t))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with y hy hUy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hf (mem_of_mem_nhds hU) hUy (le_of_lt hy))) (sub_nonneg.mpr (le_of_lt hy))
  · simp [deriv_zero_of_not_differentiableAt hd]

/-- If a C¹ function locally factors through an arbitrary scalar profile at a
nondegenerate critical point of a real function, its derivative there vanishes. -/
theorem derivative_zero_of_profile {f p P : ℝ → ℝ} {t q : ℝ}
    (hf : ContDiffAt ℝ 1 f t) (hp : ContDiffAt ℝ 1 p t)
    (hf' : deriv f t = 0) (hf'' : HasDerivAt (deriv f) q t) (hq : q ≠ 0)
    (hprofile : ∀ᶠ s in 𝓝 t, p s = P (f s)) : deriv p t = 0 := by
  by_contra hn
  have inverse := ((hp.hasStrictDerivAt le_rfl).hasStrictFDerivAt_equiv hn).eventually_left_inverse
  have near := (inverse.and hprofile).and (hf.eventually (by norm_num))
  obtain ⟨a,b,ht,hsub⟩ := near.exists_Ioo_subset
  have onI {s} (hs : s ∈ Ioo a b) := hsub hs
  have hc : ContinuousOn f (Ioo a b) := fun s hs => (onI hs).2.continuousAt.continuousWithinAt
  have hi : InjOn f (Ioo a b) := by
    intro s hs r hr eq
    have pe : p s = p r := (onI hs).1.2.trans ((congrArg P eq).trans (onI hr).1.2.symm)
    exact (onI hs).1.1.symm.trans ((congrArg _ pe).trans (onI hr).1.1)
  have hext : IsLocalExtr (deriv f) t := by
    rcases hc.strictMonoOn_of_injOn_Ioo (ht.1.trans ht.2) hi with hm | hm
    · left
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [hf']
      exact monotone_deriv_nonnegative (isOpen_Ioo.mem_nhds hs) hm.monotoneOn
    · right
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [hf']
      have negmono : MonotoneOn (fun y => -f y) (Ioo a b) :=
        fun _ ha _ hb hab => neg_le_neg (hm.antitoneOn ha hb hab)
      simpa only [deriv.neg, neg_nonneg] using
        monotone_deriv_nonnegative (isOpen_Ioo.mem_nhds hs) negmono
  exact hq (hext.hasDerivAt_eq_zero hf'')

private theorem direction_zero {p ψ : Scalar} {P : ℝ → ℝ} {x v : V}
    (hp : ContDiffAt ℝ 1 p x) (hψ : ContDiffAt ℝ 2 ψ x) (hc : grad ψ x = 0)
    (hprof : ∀ᶠ y in 𝓝 x, p y = P (ψ y))
    (hn : v ⬝ᵥ fderiv ℝ (grad ψ) x v ≠ 0) : fderiv ℝ p x v = 0 := by
  let l := fun t : ℝ => x+t • v
  have lz : l 0 = x := by simp [l]
  have hl (t : ℝ) : HasDerivAt l v t := by
    simpa [l] using (((hasDerivAt_id t).smul_const v).const_add x)
  have ls : ContDiff ℝ 2 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hψl : ContDiffAt ℝ 2 ψ (l 0) := lz.symm ▸ hψ
  have hpl : ContDiffAt ℝ 1 p (l 0) := lz.symm ▸ hp
  have hg : DifferentiableAt ℝ (grad ψ) x := coordGradient.differentiableAt.comp _
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl)
  have near : deriv (ψ ∘ l) =ᶠ[𝓝 0] fun t => v ⬝ᵥ grad ψ (l t) := by
    filter_upwards [(hl 0).continuousAt.preimage_mem_nhds
      (hψl.eventually (by norm_num))] with t ht
    change ContDiffAt ℝ 2 ψ (l t) at ht
    rw [eval_grad]
    exact (((ht.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t (hl t)).deriv
  have hg0 := (((dotCLM v).hasFDerivAt.comp _ (lz.symm ▸ hg).hasFDerivAt).comp_hasDerivAt 0 (hl 0))
  have h₂ : HasDerivAt (deriv (ψ ∘ l)) (v ⬝ᵥ fderiv ℝ (grad ψ) x v) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ near
    simpa only [lz, ContinuousLinearMap.comp_apply, Function.comp_def] using hg0
  have dz : deriv (ψ ∘ l) 0 = 0 := by simp [near.eq_of_nhds, lz, hc]
  have hprof0 : ∀ᶠ t in 𝓝 (0:ℝ), (p ∘ l) t = P ((ψ ∘ l) t) := by
    have ht : Tendsto l (𝓝 0) (𝓝 x) := lz ▸ (hl 0).continuousAt
    exact ht.eventually hprof
  have hz := derivative_zero_of_profile ((hψl.comp 0 ls.contDiffAt).of_le (by norm_num))
    (hpl.comp 0 (ls.of_le (by norm_num)).contDiffAt) dz h₂ hn hprof0
  rw [(hpl.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt 0 (hl 0) |>.deriv, lz] at hz
  exact hz

/-- A single nonzero quadratic Hessian direction forces the entire pressure
differential to vanish. The profile P has no smoothness or continuity hypothesis. -/
theorem gradient_zero_of_profile {p ψ : Scalar} {P : ℝ → ℝ} {x : V}
    (hp : ContDiffAt ℝ 1 p x) (hψ : ContDiffAt ℝ 2 ψ x) (hc : grad ψ x = 0)
    (hprof : ∀ᶠ y in 𝓝 x, p y = P (ψ y))
    (hn : ∃ n, n ⬝ᵥ fderiv ℝ (grad ψ) x n ≠ 0) : grad p x = 0 := by
  obtain ⟨n, hn⟩ := hn
  let H := fderiv ℝ (grad ψ) x
  let L := fderiv ℝ p x
  have zero {v} (hv : v ⬝ᵥ H v ≠ 0) : L v = 0 := direction_zero hp hψ hc hprof hv
  have zn := zero hn
  funext i
  let v := basisVec i
  change L v = 0
  by_cases hv : v ⬝ᵥ H v = 0
  · by_cases hplus : (v+n) ⬝ᵥ H (v+n) = 0
    · have hminus : (v-n) ⬝ᵥ H (v-n) ≠ 0 := by
        intro hm
        have hp' := hplus
        simp only [map_add, map_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
          at hp' hm
        apply hn
        change n ⬝ᵥ H n = 0
        linarith
      have hz := zero hminus
      rw [map_sub, zn, sub_zero] at hz
      exact hz
    · have hz := zero hplus
      rw [map_add, zn, add_zero] at hz
      exact hz
  · exact zero hv

end QSR.AxisPressure

namespace QSR.Target
open QSR.AxisPressure QSR.AxisHessian QSR.Rotation QSR.LocalJet Matrix Set Filter
open scoped Topology ContDiff

/-- Every critical axis point of the original Flux has zero pressure gradient.
Only pressure smoothness from Equilibrium is used. -/
theorem axis_pressure_gradient_zero {Ω : Set V} {B : Field} {p ψ : Scalar} {x : V}
    (hΩ : Domain Ω) (hp : SmoothNear (closure Ω) p) (hF : Flux Ω B p ψ)
    (hx : x ∈ closure Ω) (hc : grad ψ x = 0) : grad p x = 0 := by
  obtain ⟨γ,hγ,hin,hcrit,hdef⟩ := hF.axis
  obtain ⟨t,rfl⟩ := (hcrit _ hx).mp hc
  have hmem := hin (mem_range_self t)
  have hbound (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)
  have hψ := (smoothAt_of_near hF.smoothFlux hx).of_le (hbound 2)
  have hz (s : ℝ) : grad ψ (γ s) = 0 :=
    (hcrit _ (subset_closure (hin (mem_range_self s)))).mpr (mem_range_self s)
  have trace_ne := normal_hessian_trace_ne (hγ.2.1 t) (critical_tangent_kernel hγ hψ hz) (hdef t)
  obtain ⟨P,hP⟩ := hF.pressureProfile
  apply gradient_zero_of_profile ((smoothAt_of_near hp hx).of_le (hbound 1)) hψ hc (P := P)
  · filter_upwards [hΩ.isOpen.mem_nhds hmem] with y hy using hP _ (subset_closure hy)
  · by_contra! hall
    apply trace_ne
    apply Finset.sum_eq_zero
    intro i _
    simpa [basisVec, fieldJet, Matrix.diag] using hall (basisVec i)

#print axioms QSR.AxisPressure.derivative_zero_of_profile
#print axioms QSR.AxisPressure.gradient_zero_of_profile
#print axioms axis_pressure_gradient_zero

end QSR.Target
