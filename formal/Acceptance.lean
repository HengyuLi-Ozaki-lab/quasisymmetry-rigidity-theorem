import Witness197

/- Deliberately do not open the integration namespace when re-stating the
   physical quantifiers and checking the input witness. -/
open QSR.Target QSR.LocalJet
set_option pp.universes true
set_option pp.explicit true
set_option pp.proofs true
set_option pp.fullNames true
set_option pp.maxSteps 500000

#print QSR.Target.ConjectureA
#check @QSR.Integration.conjectureA
#check @QSR.Integration.witness197
#print QSR.Integration.conjectureA
#print QSR.Integration.witness197
#print axioms QSR.Integration.conjectureA
#print axioms QSR.Integration.witness197
#print axioms QSR.Integration.conjectureA_iff_exclusion172
#print axioms QSR.ControlWitness.joint_witness

example : ∀ (Ω : Set (Fin 3 → ℝ)) (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (p : (Fin 3 → ℝ) → ℝ), Domain Ω → Equilibrium Ω B p →
    (∃ (ψ : (Fin 3 → ℝ) → ℝ) (u : (Fin 3 → ℝ) → Fin 3 → ℝ),
      StrongQS Ω B p ψ u) →
    ∃ (ψK : (Fin 3 → ℝ) → ℝ) (uK : (Fin 3 → ℝ) → Fin 3 → ℝ),
      StrongQS Ω B p ψK uK ∧ ∀ x ∈ closure Ω, strain (fieldJet uK x) = 0 :=
  QSR.Integration.conjectureA

example : ∃ (Ω : Set V) (B : QSR.Target.Field) (p ψ : Scalar) (u : QSR.Target.Field),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u := by
  have w := QSR.ControlWitness.joint_witness
  exact ⟨_,_,_,_,_,w.1,w.2.1,w.2.2.1⟩

set_option pp.all true
#print QSR.Target.ConjectureA
#print QSR.LocalJet.V
#print QSR.LocalJet.Jet
#print QSR.LocalJet.basisVec
#print QSR.LocalJet.fieldJet
#print QSR.LocalJet.grad
#print QSR.LocalJet.curl
#print QSR.LocalJet.strain
#print QSR.Target.Scalar
#print QSR.Target.Field
#print QSR.Target.SmoothNear
#print QSR.Target.modelTorus
#print QSR.Target.SmoothEquivOn
#print QSR.Target.DefinesBoundary
#check @QSR.Target.Domain.mk
#check @QSR.Target.Equilibrium.mk
#print QSR.Target.AxisParam
#print QSR.Target.NormalDefinite
#check @QSR.Target.Flux.mk
#check @QSR.Target.StrongQS.mk
#print QSR.Target.Killing
#check @QSR.ControlWitness.joint_witness
#check @QSR.Integration.conjectureA
