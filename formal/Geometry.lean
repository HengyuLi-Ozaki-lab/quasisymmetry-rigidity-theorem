import Witness197

/- Check how the requested existential conclusion gives the two geometric
   assertions on the very same input. The radius parameter in Centered is
   the squared radius. This file is downstream of the main theorem. -/
open QSR.LocalJet QSR.Target QSR.Integration

theorem ReviewFinal.rotation (Ω : Set V) (B : QSR.Target.Field) (p ψ : Scalar)
    (u : QSR.Target.Field) (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) :
    ∃ a o, Centered Ω ψ a o ∧ ClosedRotationOutput Ω B p ψ a o := by
  have out := QSR.Integration.conjectureA Ω B p dom eq ⟨ψ, u, qs⟩
  obtain ⟨a,o,r,an,rp,circle⟩ := (output_iff_round dom eq qs).mp out
  have c : Centered Ω ψ a o := ⟨an,r,rp,circle⟩
  exact ⟨a,o,c,QSR.DC.Rate.circular_output dom eq qs c⟩

#print QSR.Rotation.K
#print QSR.Integration.Centered
#print QSR.Target.ClosedRotationOutput
#check @QSR.Target.killing_output_axis_is_circle
#check @QSR.DC.Rate.circular_output
#check @ReviewFinal.rotation
#print axioms QSR.Target.killing_output_axis_is_circle
#print axioms QSR.DC.Rate.circular_output
#print axioms ReviewFinal.rotation
