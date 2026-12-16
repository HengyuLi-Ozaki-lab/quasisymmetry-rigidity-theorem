import QSR.TokamakLocalProportionality

noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation Matrix Set Filter
open scoped Topology ContDiff

/-- A circular critical set lies in the specified plane. No open subset of
the three-dimensional interior can consist of critical points. -/
theorem circular_regular_dense_on_closure {Ω : Set V} {ψ : Scalar} (ho : Domain Ω)
    {v o : V} {R₂ : ℝ} (axis : v≠0)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂) :
    closure {x∈Ω | grad ψ x≠0}=closure Ω := by
  classical
  let D := {x∈Ω | grad ψ x≠0}
  have inner : Ω⊆closure D := by
    intro x hx
    by_contra miss
    have almost : (fun y : V => v ⬝ᵥ y) =ᶠ[𝓝 x] fun _ => v ⬝ᵥ o := by
      filter_upwards [ho.isOpen.mem_nhds hx,isClosed_closure.isOpen_compl.mem_nhds miss] with y hy outside
      have crit : grad ψ y=0 := Classical.byContradiction (fun nz => outside (subset_closure (show y∈D from ⟨hy,nz⟩)))
      have plane := ((circle y).mp ⟨subset_closure hy,crit⟩).1
      rw [dotProduct_sub] at plane
      exact sub_eq_zero.mp plane
    have linear : fderiv ℝ (fun y : V => v ⬝ᵥ y) x=dotCLM v := (dotCLM v).hasFDerivAt.fderiv
    have eq := almost.fderiv_eq (𝕜:=ℝ)
    rw [linear,fderiv_const] at eq
    have self : v ⬝ᵥ v=0 := DFunLike.congr_fun eq v
    exact axis (dotProduct_self_eq_zero.mp self)
  exact Subset.antisymm (closure_mono (show D⊆Ω from fun _ h => h.1)) (closure_minimal inner isClosed_closure)

/-- Closed-domain constant proportionality from equality at regular interior
points. No extension of the original fields outside their smooth domain is used. -/
theorem circular_const_multiple_on_closure {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (hq : StrongQS Ω B p ψ u) {v o : V} {R₂ c : ℝ} (axis : v≠0)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (prop : ∀ x∈Ω, grad ψ x≠0 → K v o x=c • u x) :
    ∀ x∈closure Ω, K v o x=c • u x := by
  let D := {x∈Ω | grad ψ x≠0}
  have closed : IsClosed {x∈closure Ω | K v o x=c • u x} := by
    apply isClosed_closure.isClosed_eq
    · exact ((crossCLM v).continuous.comp (continuous_id.sub continuous_const)).continuousOn
    · exact continuousOn_const.smul (fun x hx => (smoothAt_of_near hq.smoothU hx).continuousAt.continuousWithinAt)
  have eq : D⊆{x∈closure Ω | K v o x=c • u x} := fun _ hx => ⟨subset_closure hx.1,prop _ hx.1 hx.2⟩
  have inc := closure_minimal eq closed
  have same : closure D=closure Ω := circular_regular_dense_on_closure ho axis circle
  intro x hx
  exact (inc (same.symm ▸ hx)).2

#print axioms circular_regular_dense_on_closure
#print axioms circular_const_multiple_on_closure
end QSR.Target
