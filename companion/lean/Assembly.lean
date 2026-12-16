import FinalUc

/- Standalone assembly from the seven sector exclusions.
   The root module Witness197 is deliberately absent here. -/
open QSR.LocalJet QSR.Target QSR.Integration

namespace QSRPaper

theorem stationary : ¬ Witness80 0 := by
  intro w
  obtain ⟨_, _, _, _, _, _, _, _, _, _, last⟩ := witness196 w
  exact reject196 last

theorem noSector (i : Fin 7) : ¬ Witness80 i := by
  fin_cases i
  · exact stationary
  · exact witness172
  · exact witness170
  · exact not_radial93
  · exact no_four158
  · exact not_line82
  · exact not_rotating81

theorem sameEquilibrium : QSR.Target.ConjectureA := by
  by_contra failure
  obtain ⟨i, hi⟩ := counterexample_iff_general80.mp failure
  exact noSector i hi

theorem rotation (Ω : Set V) (B : QSR.Target.Field) (p ψ : Scalar)
    (u : QSR.Target.Field) (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) :
    ∃ a o, Centered Ω ψ a o ∧ ClosedRotationOutput Ω B p ψ a o := by
  have out := sameEquilibrium Ω B p dom eq ⟨ψ, u, qs⟩
  obtain ⟨a,o,r,ha,hr,hc⟩ := (output_iff_round dom eq qs).mp out
  have cent : Centered Ω ψ a o := ⟨ha, r, hr, hc⟩
  exact ⟨a, o, cent, QSR.DC.Rate.circular_output dom eq qs cent⟩

end QSRPaper
#print QSR.Target.ConjectureA
#print QSR.Target.ClosedRotationOutput
#check @QSRPaper.rotation
#print axioms QSRPaper.stationary
#print axioms QSRPaper.noSector
#print axioms QSRPaper.sameEquilibrium
#print axioms QSRPaper.rotation
