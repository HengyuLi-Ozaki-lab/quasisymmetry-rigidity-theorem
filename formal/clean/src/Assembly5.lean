import Assembly4
import Morse

/-! Direct physical necessity and the smaller boundary of the main result. -/
noncomputable section
namespace QSR.Integration
open QSR.LocalJet QSR.Target QSR.AxisData QSR.Source Set

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

/-- An actual nonround input yields one fixed analytic marked trajectory
and a single set of constants with the six corrected equations. -/
theorem nonround_six (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (nr : ¬ Round Ω Ψ) :
    ∃ (m : Mark Ω B Ψ) (r : Remaining), Ready u m ∧ m.Sections u p r ∧ m.CorrectRows r ∧
      (((∃ s, Pivot.Ordinary m s) ∧ ∀ K : Set ℝ, IsCompact K →
        {s ∈ K | ¬ Pivot.Ordinary m s}.Finite) ∨ Pivot.PinneyCase m) := by
  obtain ⟨m,ready⟩ := nonround_ready ho he hq nr
  obtain ⟨r,sec,rows⟩ := ready.six_rows ho he hq
  exact ⟨m,r,ready,sec,rows,Pivot.dichotomy ready ho he hq⟩

theorem noReady_iff_exclusions : NoReady ↔ ExcludeOrdinary ∧ ExcludePinney :=
  noReady_iff_sections.trans ⟨And.right,fun h => ⟨sectionLift,h⟩⟩

theorem conjectureA_iff_exclusions_sources : QSR.Target.ConjectureA ↔
    (ExcludeOrdinary ∧ ExcludePinney) ∧ SourceWitnesses := by
  rw [conjectureA_iff_periodic_and_weighted,noReady_iff_exclusions,witnesses_iff]

theorem conjectureA_of_four {choice : Ord.Lead.SecondModel}
    (fourth : Ord.Lead.FourthRep choice)
    (closed : Ord.NoFreeOrbit (Ord.Lead.model choice))
    (permanent : PinneyLaurent) (geometry : DC.GeometryInput) :
    QSR.Target.ConjectureA :=
  conjectureA_of_morse morseLift fourth closed permanent geometry

end QSR.Integration
