import PinScale

namespace QSR.Integration
open QSR.Target QSR.LocalJet Set

def PinneyContractions : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining), Ready u m → m.Sections u p r → m.CorrectRows r →
    Pivot.PinneyCase m →
    PinCert.FourScalars (Pivot.c m) (Pivot.M m) (Pivot.t₀ m)

theorem pinneyScalars_of_contractions (pr : PinneyContractions) : PinneyScalars := by
  intro Ω B p Ψ u ho he hq m r ready sec rows pin
  have eq := pr Ω B p Ψ u ho he hq m r ready sec rows pin
  obtain ⟨hc,hm⟩ := pin.signs
  have hp : 0 < Pivot.M m := by linarith
  exact ⟨Pivot.t₀ m * Pivot.M m / Pivot.c m,PinCert.normalized_system hc hp eq⟩

theorem pinneyProjection_of_contractions (pr : PinneyContractions) : PinneyProjection :=
  pinneyProjection_of_scalars (pinneyScalars_of_contractions pr)

end QSR.Integration
