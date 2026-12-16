import QSR.Release2.a1.profile_gluing
import QSR.Release2.a1.wall_section
import QSR.Release2.md.remaining_front

/-! Full T2 output from closed-domain invariance, with no condition (N).
The precise remaining interior continuation condition is equivalent to the
whole-domain output with the prescribed rotation and a monotone relabelling. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport Set Matrix Filter
open scoped ContDiff Topology

def ClosedRotationOutput (Ω : Set V) (B : Field) (p ψ : Scalar) (a o : V) : Prop :=
  ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (StrictMono F ∨ StrictAnti F) ∧ (∀ t, deriv F t≠0) ∧
    StrongQS Ω B p (F ∘ ψ) (K a o) ∧ Killing Ω (K a o) ∧
    ∀ y∈frontier Ω, grad (F ∘ ψ) y≠0 ∧ ∀ ρ, DefinesBoundary Ω y ρ → fderiv ℝ ρ y (K a o y)=0

theorem strongQS_circular_output_of_closed_invariance {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ha : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (inv : ∀ y∈closure Ω, variation (K a o) B y=0 ∧ act (K a o) ψ y=0) :
    ClosedRotationOutput Ω B p ψ a o := by
  have wall (x : V) (hx : x∈frontier Ω) := (strongQS_boundary_regular_tangent ho q hx).1
  have ambient (x : V) (hx : x ∈ frontier Ω) :
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (rotationFluxCoefficient B ψ a o) y := by
    obtain ⟨U,ou,cu,su⟩ := he.smoothB
    obtain ⟨W,ow,cw,sw⟩ := q.flux.smoothFlux
    have gr := coordGradient.contDiff.contDiffAt.comp x ((sw.contDiffAt (ow.mem_nhds (cw hx.1))).fderiv_right (m:=∞) (by simp))
    filter_upwards [ou.mem_nhds (cu hx.1),ow.mem_nhds (cw hx.1),gr.continuousAt.eventually_ne (wall x hx)] with y yu yw nz
    have n := coordGradient.contDiff.contDiffAt.comp y ((sw.contDiffAt (ow.mem_nhds yw)).fderiv_right (m:=∞) (by simp))
    have k : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
    have prod := (crossCLM.contDiff.contDiffAt.comp y (su.contDiffAt (ou.mem_nhds yu))).clm_apply k.contDiffAt
    exact ((dotCLM.contDiff.contDiffAt.comp y prod).clm_apply n).div
      ((dotCLM.contDiff.contDiffAt.comp y n).clm_apply n) (dotProduct_self_eq_zero.not.mpr nz)
  obtain ⟨A,sm,factor,ax⟩ := circular_rotation_profile_from_wall_germ ho he q ha rp circle inv
    (fun x hx => regular_wall_profile_local ho q.flux hx (wall x hx) (ambient x hx))
  obtain ⟨F,smooth,mono,nz,_,fields,kill,tangent⟩ := strongQS_closed_rotation_of_flux_profile ho he q ha
    (fun y hy => (inv y hy).1) ⟨univ,isOpen_univ,subset_univ _,sm.contDiffOn⟩ factor ax
  exact ⟨F,smooth,mono,nz,fields,kill,tangent⟩

theorem closedRotationOutput_invariance {Ω : Set V} {B : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (f : Flux Ω B p ψ)
    {a o : V} (out : ClosedRotationOutput Ω B p ψ a o) :
    ∀ y∈closure Ω, variation (K a o) B y=0 ∧ act (K a o) ψ y=0 := by
  obtain ⟨F,hF,_,nz,q,_,_⟩ := out
  have sk : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have interior (x : V) (hx : x∈Ω) : variation (K a o) B x=0 ∧ act (K a o) ψ x=0 := by
    have ids := interior_identities ho he q hx
    refine ⟨ids.2.1,?_⟩
    have jet := (((hF.differentiable (by simp)) (ψ x)).hasDerivAt.comp_hasFDerivAt x
      ((smoothAt_of_near f.smoothFlux (subset_closure hx)).differentiableAt (by simp)).hasFDerivAt).fderiv
    have zero := ids.1
    rw [jet,ContinuousLinearMap.smul_apply,smul_eq_mul] at zero
    exact (mul_eq_zero.mp zero).resolve_left (nz _)
  have first : EqOn (variation (K a o) B) (fun _ => 0) Ω := fun y hy => (interior y hy).1
  have second : EqOn (act (K a o) ψ) (fun _ => 0) Ω := fun y hy => (interior y hy).2
  have smooth : ContinuousOn (variation (K a o) B) (closure Ω) := by
    intro y hy
    have hb := smoothAt_of_near he.smoothB hy
    exact (((hb.fderiv_right (m:=∞) (by simp)).clm_apply sk.contDiffAt).sub
      ((sk.contDiffAt.fderiv_right (m:=∞) (by simp)).clm_apply hb)).continuousAt.continuousWithinAt
  have actC : ContinuousOn (act (K a o) ψ) (closure Ω) := fun y hy =>
    (((smoothAt_of_near f.smoothFlux hy).fderiv_right (m:=∞) (by simp)).clm_apply
      sk.contDiffAt).continuousAt.continuousWithinAt
  exact fun y hy => ⟨first.of_subset_closure smooth continuousOn_const subset_closure Subset.rfl hy,
    second.of_subset_closure actC continuousOn_const subset_closure Subset.rfl hy⟩

theorem strongQS_circular_output_iff_degenerate_front_extension
    {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u)
    {v o : V} {R₂ : ℝ} (axis : v≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂) :
    let G := {y : V | variation (K v o) B y=0 ∧ act (K v o) ψ y=0}
    ClosedRotationOutput Ω B p ψ v o ↔
      ∀ a : ℝ, (∀ y∈closure Ω, grad ψ y=0 → ψ y=a) → ∀ w∈Ω, grad ψ w≠0 →
        0 < |ψ w-a| → (∀ y∈closure Ω, |ψ y-a| < |ψ w-a| → G∈𝓝 y) →
        let S := {y∈closure Ω | ψ y=ψ w}
        ((∀ y∈S, B y ⬝ᵥ u y=0) ∨ ∀ y∈S, strength B y=strength B w) → G∈𝓝 w := by
  exact (Iff.intro (closedRotationOutput_invariance ho he q.flux)
    (strongQS_circular_output_of_closed_invariance ho he q axis rp circle)).trans
    (strongQS_circular_invariance_iff_degenerate_front_extension ho he q axis rp circle)

#print axioms strongQS_circular_output_of_closed_invariance
#print axioms closedRotationOutput_invariance
#print axioms strongQS_circular_output_iff_degenerate_front_extension
end QSR.Target
