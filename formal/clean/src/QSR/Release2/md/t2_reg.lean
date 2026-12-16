import QSR.Release2.mb.closed_domain
import QSR.Release2.md.parallel
import QSR.Release2.md.coefficient_N
import QSR.Release2.md.closure
import QSR.Release2.md.output

/-! The closed-domain smooth circular-axis theorem under (N), with the output
in the original fields and the original outer boundary defining functions. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation Set Matrix
open scoped ContDiff Topology

/-- The original nondegeneracy condition and circular axis force the same
nonzero proportionality constant throughout the original closed domain. -/
theorem strongQS_circular_N_constant_on_closure {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {v o : V} {R₂ : ℝ} (axis : v≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (condition : NondegenerateFluxSurfaces Ω B u ψ) :
    ∃ c : ℝ, c≠0 ∧ ∀ y∈closure Ω, K v o y=c • u y := by
  have symm := strongQS_circular_N_closed_invariance ho he hq axis rp circle condition
  have par := strongQS_regular_rotation_parallel ho he hq condition v o symm
  obtain ⟨c,cn,prop⟩ := regular_rotation_constant_of_N ho he hq condition axis
    (fun y hy _ => (symm y (subset_closure hy)).1) par
  exact ⟨c,cn,circular_const_multiple_on_closure ho hq axis circle prop⟩

/-- T2-reg (M-c and M-d). Both defects vanish on the closed domain; the
global linear relabelling supplies the output and has nonzero slope up to and
beyond both endpoints. The generating rotation is tangent for every local
regular defining function of the original outer boundary. -/
theorem strongQS_circular_N_closed_killing_output {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {v o : V} {R₂ : ℝ} (axis : v≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (condition : NondegenerateFluxSurfaces Ω B u ψ) :
    (∀ y∈closure Ω, variation (K v o) B y=0 ∧ act (K v o) ψ y=0) ∧
    ∃ (c : ℝ) (F : ℝ → ℝ), c≠0 ∧ (∀ y∈closure Ω, K v o y=c • u y) ∧
      (∀ s,F s=c*s) ∧ ContDiff ℝ ∞ F ∧ (StrictMono F ∨ StrictAnti F) ∧
      (∀ s,deriv F s=c ∧ deriv F s≠0) ∧ StrongQS Ω B p (F ∘ ψ) (K v o) ∧ Killing Ω (K v o) ∧
      ∀ y∈frontier Ω, grad (F ∘ ψ) y≠0 ∧ ∀ ρ, DefinesBoundary Ω y ρ → fderiv ℝ ρ y (K v o y)=0 := by
  obtain ⟨c,cn,prop⟩ := strongQS_circular_N_constant_on_closure ho he hq axis rp circle condition
  obtain ⟨F,formula,sm,mono,d,out,kill,bd⟩ := closed_rotation_linear_relabel_output ho he hq cn prop
  exact ⟨strongQS_circular_N_closed_invariance ho he hq axis rp circle condition,
    c,F,cn,prop,formula,sm,mono,d,out,kill,bd⟩

/-- Existential input and output quantifiers for the T2-reg subclass, with
the original magnetic field, pressure and domain. -/
theorem circular_N_input_has_killing_output (Ω : Set V) (B : Field) (p : Scalar)
    (ho : Domain Ω) (he : Equilibrium Ω B p)
    (input : ∃ (ψ : Scalar) (u : Field) (v o : V) (R₂ : ℝ),
      StrongQS Ω B p ψ u ∧ v≠0 ∧ 0<R₂ ∧
      (∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂) ∧
      NondegenerateFluxSurfaces Ω B u ψ) :
    ∃ (ψK : Scalar) (uK : Field), StrongQS Ω B p ψK uK ∧ Killing Ω uK := by
  obtain ⟨ψ,u,v,o,R₂,hq,axis,rp,circ,cond⟩ := input
  exact closed_rotation_has_killing_output ho he hq
    (strongQS_circular_N_constant_on_closure ho he hq axis rp circ cond)

end QSR.Target
namespace QSR.ControlWitness
open QSR.Target QSR.Rotation QSR.RotationVariation
/-- Apply the final subclass theorem itself to the same control as T0 and T1. -/
theorem instantiate_T2_reg :
    (∀ y∈closure omega, variation (K axisNormal 0) B y=0 ∧ act (K axisNormal 0) psi y=0) ∧
    ∃ χ : Scalar, StrongQS omega B p χ (K axisNormal 0) ∧ Killing omega (K axisNormal 0) := by
  obtain ⟨dom,equ,qs,v,rp,circ,_⟩ := joint_witness
  obtain ⟨inv,_,F,_,_,_,_,_,_,out,kill,_⟩ :=
    strongQS_circular_N_closed_killing_output dom equ qs v rp circ witness_condition_N
  exact ⟨inv,F ∘ psi,out,kill⟩
end QSR.ControlWitness
#print axioms QSR.Target.strongQS_circular_N_constant_on_closure
#print axioms QSR.Target.strongQS_circular_N_closed_killing_output
#print axioms QSR.Target.circular_N_input_has_killing_output
#print axioms QSR.ControlWitness.instantiate_T2_reg
