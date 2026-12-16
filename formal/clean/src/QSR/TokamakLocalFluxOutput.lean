import QSR.TokamakLocalProportionality
import QSR.TokamakFluxFront

/-! A genuine Revision-4 `StrongQS` and `Killing` output on an open subset
with the entire axis and a flux-level boundary. The trimmed domain does not
need a solid-torus chart in these two predicates. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.FluxTransport Matrix Set Filter Metric
open scoped Topology ContDiff
open private scaled_grad from QSR.CanonicalOutput
open private generator_nonzero_inside from QSR.DenseRank

/-- Transfer the original fields and flux to a smaller flux-bounded open
set. Pointwise agreement of the Euclidean rotation on its interior suffices. -/
theorem tokamak_killing_output_on_flux_subdomain {Ω U : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (op : IsOpen U) (sub : closure U ⊆ Ω)
    (axis : ∀ x∈closure Ω, grad ψ x=0 → x∈U)
    (boundary : ∃ b : ℝ, ∀ x∈frontier U, ψ x=b)
    {c : ℝ} (cn : c≠0) {a o : V} (parallel : ∀ x∈U, K a o x=c • u x) :
    StrongQS U B p (fun x => c*ψ x) (K a o) ∧ Killing U (K a o) := by
  let v := fun x => c • u x
  have vSmooth : SmoothNear (closure Ω) v := by
    obtain ⟨D,od,sd,sm⟩ := hq.smoothU
    exact ⟨D,od,sd,contDiffOn_const.smul sm⟩
  have scaled := strongQS_scale_on_closure ho he hq cn vSmooth (fun _ _ => rfl)
  have incl : closure U ⊆ closure Ω := sub.trans subset_closure
  have incl' : U ⊆ Ω := subset_closure.trans sub
  obtain ⟨γ,reg,inΩ,critical,normal⟩ := scaled.flux.axis
  have inU : range γ ⊆ U := by
    intro x hx
    have cl := subset_closure (inΩ hx)
    have z := (critical x cl).mpr hx
    rw [scaled_grad ((smoothAt_of_near hq.flux.smoothFlux cl).differentiableAt (by simp))] at z
    exact axis x cl ((smul_eq_zero.mp z).resolve_left cn)
  have flux : Flux U B p (fun x => c*ψ x) := by
    obtain ⟨D,od,ins,sm⟩ := scaled.flux.smoothFlux
    obtain ⟨b,bd⟩ := boundary
    obtain ⟨P,pressure⟩ := scaled.flux.pressureProfile
    exact ⟨⟨D,od,incl.trans ins,sm⟩,fun x hx => scaled.flux.fieldTangent x (incl' hx),
      ⟨c*b,fun x hx => congrArg (fun y => c*y) (bd x hx)⟩,
      ⟨γ,reg,inU,fun x hx => critical x (incl hx),normal⟩,⟨P,fun x hx => pressure x (incl hx)⟩⟩
  have localEq (x : V) (hx : x∈U) : K a o =ᶠ[𝓝 x] v := by
    filter_upwards [op.mem_nhds hx] with y hy using parallel y hy
  have smoothX : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have hx0 := inU (mem_range_self 0)
  refine ⟨⟨flux,⟨univ,isOpen_univ,subset_univ _,smoothX.contDiffOn⟩,
      ⟨γ 0,subset_closure hx0,by rw [parallel _ hx0]; exact smul_ne_zero cn (generator_nonzero_inside ho he hq (incl' hx0))⟩,?_,?_,?_⟩,?_⟩
  · intro x hx
    have jet : fieldJet (K a o) x = fieldJet v x := by ext i j; simp only [fieldJet,(localEq x hx).fderiv_eq (𝕜:=ℝ)]
    rw [jet]; exact scaled.divZero x (incl' hx)
  · intro x hx
    rw [show K a o x=v x from (localEq x hx).self_of_nhds]
    exact scaled.crossEq x (incl' hx)
  · intro x hx
    have values := localEq x hx
    have dots : (fun y => K a o y ⬝ᵥB y) =ᶠ[𝓝 x] fun y => v y ⬝ᵥ B y :=
      values.mono fun y hy => congrArg (fun w => w ⬝ᵥ B y) hy
    have gradEq : grad (fun y => K a o y ⬝ᵥ B y) x = grad (fun y => v y ⬝ᵥ B y) x :=
      funext fun i => congrArg (fun A : V →L[ℝ] ℝ => A (basisVec i)) dots.fderiv_eq
    rw [values.self_of_nhds,gradEq]
    exact scaled.covectorEq x (incl' hx)
  · intro x _
    have dx : fderiv ℝ (K a o) x=crossCLM a :=
      ((crossCLM a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)).fderiv
    ext i j; fin_cases i <;> fin_cases j <;> simp [strain,fieldJet,dx,crossCLM,cross_apply,basisVec]

/-- A concrete flux interval with all the original QS axioms and the same
fixed Euclidean rotation on its closure. The input is the local commutator
tube used in the smooth circular-axis theorem. -/
theorem tokamak_flux_core_killing_output_of_tube {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) {a o : V} (ha : a≠0)
    (tube : ∃ ε : ℝ, 0<ε ∧ ∀ x∈closure Ω, grad ψ x=0 → ∀ y : V,
      (y-x) ⬝ᵥ (y-x) ≤ ε^2 → y∈Ω ∧ QSR.RotationVariation.variation (K a o) B y=0) :
    ∃ (c α ρ : ℝ), c≠0 ∧ 0<ρ ∧ let D := Ω ∩ {x : V | |ψ x-α|<ρ}
      IsOpen D ∧ (∀ x∈closure Ω, grad ψ x=0 → x∈D) ∧ closure D ⊆ Ω ∧
      (∃ b : ℝ, ∀ x∈frontier D, ψ x=b) ∧ (∀ x∈closure D, K a o x=c • u x) ∧
      StrongQS D B p (fun x => c*ψ x) (K a o) ∧ Killing D (K a o) := by
  obtain ⟨c,ε,cn,ep,prop⟩ := tokamak_axis_rotation_proportional_of_tube ho he hq ha tube
  let U := interior {y : V | K a o y=c • u y}
  have contains (x : V) (hx : x∈closure Ω) (crit : grad ψ x=0) : x∈U := by
    apply mem_interior_iff_mem_nhds.mpr
    have dis : Continuous (fun y : V => (y-x) ⬝ᵥ (y-x)) :=
      (dotCLM.continuous.comp (continuous_id.sub continuous_const)).clm_apply (continuous_id.sub continuous_const)
    have close : ∀ᶠ y in 𝓝 x, (y-x) ⬝ᵥ (y-x) < ε^2 := dis.continuousAt.eventually_lt continuousAt_const (by simp; positivity)
    exact close.mono fun y hy => (prop x hx crit y hy.le).2
  obtain ⟨α,ρ,rp,op,axis,sub,bd⟩ := tokamak_flux_core_in_axis_neighborhood ho hq.flux (U:=U) isOpen_interior contains
  let D := Ω ∩ {x : V | |ψ x-α|<ρ}
  have same (x : V) (hx : x∈closure D) : K a o x=c • u x :=
    interior_subset (s:={y : V | K a o y=c • u y}) (sub hx).2
  have inside : closure D ⊆ Ω := fun _ hx => (sub hx).1
  exact ⟨c,α,ρ,cn,rp,op,axis,inside,bd,same,tokamak_killing_output_on_flux_subdomain ho he hq op inside axis bd cn
    (fun x hx => same x (subset_closure hx))⟩

#print axioms tokamak_flux_core_killing_output_of_tube

#print axioms tokamak_killing_output_on_flux_subdomain
end QSR.Target
