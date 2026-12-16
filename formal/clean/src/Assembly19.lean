import Cases19
import BandTransport18

/-! Exact reduction on measured fibers. This module is independent of
the permanent-branch calculation, which is joined separately. -/
noncomputable section
namespace QSR.Integration.Ord
open QSR.Target QSR.LocalJet AxisField

def NoBranches : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r → m.CorrectRows r →
    let A := Lead.system m.a m.b m.lam r
    Identification m r A →
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) →
    ∀ P : ℝ, Obstruction h A P →
      intrinsic h = L h 3 → 1 ≤ Algebra.trdeg ℂ (intrinsic h) →
      Algebra.trdeg ℂ (intrinsic h) ≤ 7 →
      ∀ f, MeasuredFiber h f → Alternatives h f → False

theorem no_branches_iff : NoBranches ↔ NoFreeOrbit Lead.system := by
  rw [← no_obstruction_iff]
  constructor
  · intro no Ω B p Ψ u ho he hq m r h sec rows A idn eq P ex
    obtain ⟨f,mark,alts⟩ := measured_alternatives h rows ex.trajectory
    obtain ⟨lo,hi⟩ := dimension h rows ex.trajectory
    exact no Ω B p Ψ u ho he hq m r h sec rows idn eq P ex
      (seven h rows ex.trajectory.hasRegular).1 lo hi f mark alts
  · intro no Ω B p Ψ u ho he hq m r h sec rows A idn eq P ex
    exact (no Ω B p Ψ u ho he hq m r h sec rows idn eq P ex).elim

end QSR.Integration.Ord
