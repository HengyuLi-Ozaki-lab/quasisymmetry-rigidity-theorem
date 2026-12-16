import Dimension17
import Assembly13

/-! Reduction of the unmodified Revision 4 statement. The extra data are
consequences on the very same marked trajectory. Neither field exclusion
nor the final collar estimates are asserted here. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}

theorem regular_marks (h : Ready u m) (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) :
    (∃ s, Pivot.Ordinary m s) ∧
      ∀ L : Set ℝ, IsCompact L → {s ∈ L | ¬ Pivot.Ordinary m s}.Finite :=
  (Pivot.dichotomy h ho he hq).resolve_right fun pin =>
    Ord.Lead.Perm.Body.FiveJet.no_permanent h pin ho he hq

namespace Ord
open AxisField

structure Seven (h : Ready u m) (A : Data) (P : ℝ) : Prop extends Obstruction h A P where
  closed : intrinsic h = L h 3
  generators : ∃ b : Bool, intrinsic h = Principal.chart δ (inc (curvature h)) (inc (shear h)) b
  bounds : 1 ≤ Algebra.trdeg ℂ (intrinsic h) ∧ Algebra.trdeg ℂ (intrinsic h) ≤ 7

theorem Obstruction.seven {h : Ready u m} {P : ℝ} {A : Data} {r : Remaining}
    (ex : Obstruction h A P) (rows : m.CorrectRows r) : Seven h A P := by
  obtain ⟨closed,chart⟩ := AxisField.seven h rows ex.trajectory.hasRegular
  exact ⟨ex,closed,chart,dimension h rows ex.trajectory⟩

theorem nonround_seven (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (nr : ¬ Round Ω Ψ) :
    ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ m.CorrectRows r ∧
      let A := Lead.system m.a m.b m.lam r
      Identification m r A ∧
      (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
      ∃! P, Seven h A P := by
  obtain ⟨m,r,h,sec,rows,ident,eq,orb,_⟩ := Lead.nonround_free ho he hq nr
  obtain ⟨P,ex,uniq⟩ := orb.obstruction h
  exact ⟨m,r,h,sec,rows,ident,eq,P,ex.seven rows,fun i q => uniq i q.toObstruction⟩

def NoSeven : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r → m.CorrectRows r →
    let A := Lead.system m.a m.b m.lam r
    Identification m r A →
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) →
    ∀ P : ℝ, Seven h A P → False

theorem no_seven_iff : NoSeven ↔ NoFreeOrbit Lead.system := by
  rw [← no_obstruction_iff]
  constructor
  · intro no Ω B p Ψ u ho he hq m r h sec rows A idn eq P ex
    exact no Ω B p Ψ u ho he hq m r h sec rows idn eq P (ex.seven rows)
  · intro no Ω B p Ψ u ho he hq m r h sec rows A idn eq P ex
    exact no Ω B p Ψ u ho he hq m r h sec rows idn eq P ex.toObstruction

end Ord

theorem axis_iff_seven : Axis ↔ Ord.NoSeven :=
  axis_iff_no_free.trans Ord.no_seven_iff.symm

theorem conjectureA_iff_seven : QSR.Target.ConjectureA ↔
    Ord.NoSeven ∧ QSR.Source.SourceWitnesses := by
  rw [Ord.no_seven_iff,conjectureA_iff_no_free]

theorem conjectureA_of_seven (ordinary : Ord.NoSeven) (transport : DC.PairTransport) :
    QSR.Target.ConjectureA :=
  conjectureA_of_no_free (Ord.no_seven_iff.mp ordinary) (DC.geometry_of_pair transport)

end QSR.Integration
