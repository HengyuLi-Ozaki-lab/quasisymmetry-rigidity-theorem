import QSR.Release2.a3_turn.turn_isodynamic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The physical generator pairing and every flux-normal derivative descend to one
common scalar function on a full interval of regular *closed-domain* levels. -/
noncomputable section
namespace QSR.OuterPairing
open QSR.LocalJet QSR.Target QSR.FluxTransport QSR.TransverseFlux QSR.GradedFront
open QSR.TokamakMeridionalObstruction QSR.RotationVariation Set Filter Matrix
open scoped Topology ContDiff
open private normal_one from QSR.Release2.a3_turn.turn_intrinsic
open private deriv_smooth from QSR.TokamakRegularInterface

private theorem pairing_eq (B u : Field) : pairing B u=tokamakGeneratorDot B u :=
  funext fun z => dotProduct_comm (B z) (u z)

private theorem level_value {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {w : V} (iw : w∈Ω) (rw : grad ψ w≠0) :
    ∀ y∈closure Ω,ψ y=ψ w → pairing B u y=pairing B u w := by
  obtain ⟨P,pg⟩ := qs.flux.pressureProfile
  obtain ⟨_,inside,regular⟩ := tokamak_regular_level_geometry dom qs.flux iw rw
  rw [pairing_eq]
  apply strongQS_scalar_constant_on_regular_level dom eq qs iw rw
  · intro y hy
    exact ((dotCLM.differentiableAt.comp y ((smoothAt_of_near qs.smoothU hy.1).differentiableAt (by simp))).clm_apply
      ((smoothAt_of_near eq.smoothB hy.1).differentiableAt (by simp)))
  · intro y hy
    have d := (tokamak_regular_current dom eq qs (inside hy) pg (regular y hy)).2.2.1
    have b : fderiv ℝ ψ y (B y)=0 := (eval_grad ..).symm ▸ qs.flux.fieldTangent _ (inside hy)
    have u' := (interior_identities dom eq qs (inside hy)).1
    simp only [d,ContinuousLinearMap.smul_apply,smul_eq_mul,b,u',mul_zero,and_self]

private theorem scalar_derivative_smooth {G : ℝ→ℝ} {t : ℝ} (sg : ContDiffAt ℝ ∞ G t) (k : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv k G) t := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using sg
  | succ k ih => rw [iteratedDeriv_succ]; exact deriv_smooth ih

/-- One and the same germ determines the complete levels, including the normal
derivatives at every spatial point, not just at the original section. -/
theorem pairing_profile_jets {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {w : V} (iw : w∈Ω) (rw : grad ψ w≠0) :
    ∃ G : ℝ→ℝ,∀ᶠ t in 𝓝 (ψ w),ContDiffAt ℝ ∞ G t ∧
      ∀ z∈closure Ω,ψ z=t → z∈Ω ∧ grad ψ z≠0 ∧
        ∀ k : ℕ,normalJet ψ (pairing B u) k z=iteratedDeriv k G t := by
  obtain ⟨_,_,pr⟩ := strongQS_regular_interface_profiles dom eq qs
  obtain ⟨G,germ⟩ := pr w iw rw
  have ψs := smoothAt_of_near qs.flux.smoothFlux (subset_closure iw)
  have nder : (fderiv ℝ ψ w).toLinearMap≠0 := by
    intro h
    exact rw (funext fun i => LinearMap.congr_fun h (basisVec i))
  have maps := (ψs.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (Module.Dual.range_eq_top_of_ne_zero nder)
  have localValues : ∀ᶠ t in 𝓝 (ψ w), ContDiffAt ℝ ∞ G t ∧
      ∀ z∈closure Ω,ψ z=t → z∈Ω ∧ grad ψ z≠0 ∧ pairing B u z=G t := by
    rw [←maps,Filter.eventually_map]
    filter_upwards [germ] with a ha
    refine ⟨ha.smoothC,?_⟩
    obtain ⟨_,inside,regular⟩ := tokamak_regular_level_geometry dom qs.flux ha.mem ha.regular
    intro z hz eqn
    have iz : z∈{v∈closure Ω | ψ v=ψ a} := ⟨hz,eqn⟩
    exact ⟨inside iz,regular z iz,(level_value dom eq qs ha.mem ha.regular z hz eqn).trans
      ((congrFun (pairing_eq B u) a).trans ha.generator)⟩
  obtain ⟨J,values,jo,wj⟩ := _root_.mem_nhds_iff.mp localValues
  let O := Ω ∩ ψ ⁻¹' J
  have cts : ContinuousOn ψ Ω := fun _ hz => (smoothAt_of_near qs.flux.smoothFlux (subset_closure hz)).continuousAt.continuousWithinAt
  have op : IsOpen O := cts.isOpen_inter_preimage dom.isOpen jo
  have jet (k : ℕ) : ∀ z∈O,normalJet ψ (pairing B u) k z=iteratedDeriv k G (ψ z) := by
    induction k with
    | zero => intro z hz;exact (values hz.2).2 z (subset_closure hz.1) rfl |>.2.2
    | succ k ih =>
      intro z hz
      have gp : normalJet ψ (pairing B u) k =ᶠ[𝓝 z] iteratedDeriv k G ∘ ψ :=
        Filter.mem_of_superset (op.mem_nhds hz) fun v hv => ih v hv
      have d := (((scalar_derivative_smooth (values hz.2).1 k).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z
        ((smoothAt_of_near qs.flux.smoothFlux (subset_closure hz.1)).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq gp
      change fderiv ℝ (normalJet ψ (pairing B u) k) z (fluxNormal ψ z)=_
      rw [d.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,show fderiv ℝ ψ z (fluxNormal ψ z)=1 from
        normal_one ((values hz.2).2 z (subset_closure hz.1) rfl).2.1,mul_one,iteratedDeriv_succ]
  refine ⟨G,Filter.mem_of_superset (jo.mem_nhds wj) ?_⟩
  intro t ht
  refine ⟨(values ht).1,?_⟩
  intro z hz zt
  obtain ⟨iz,rz,_⟩ := (values ht).2 z hz zt
  exact ⟨iz,rz,fun k => (jet k z ⟨iz,show ψ z∈J from zt.symm ▸ ht⟩).trans (congrArg (iteratedDeriv k G) zt)⟩

#print axioms pairing_profile_jets
end QSR.OuterPairing
