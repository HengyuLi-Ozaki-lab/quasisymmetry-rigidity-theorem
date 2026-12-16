import FourChecks

/-! Seven necessary numerators from a genuine field. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Source Set
open Ord.Lead.Perm Ord.Lead.Perm.Body Ord.Lead.Perm.Body.Step Ord.Lead.Perm.Body.Four

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {h : Ready u m} {pin : Pivot.PinneyCase m}

theorem through_seven_iff (n : Normal m r) :
    ThroughSeven h pin r ↔ ThroughFour h pin r := by
  refine ⟨And.left,fun a => ?_⟩
  have s := seven n a
  exact ⟨a,s,consequence pin s⟩

theorem permanent_seven (ready : Ready u m) (caseP : Pivot.PinneyCase m)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    ∃ r : Remaining, m.Sections u p r ∧ m.CorrectRows r ∧ Entry m r ∧ Normal m r ∧
      ThroughSeven ready caseP r := by
  obtain ⟨r,sec,rows,ent,n,a⟩ := permanent_fourth ready caseP ho he hq
  exact ⟨r,sec,rows,ent,n,(through_seven_iff n).mpr a⟩

theorem nonround_with_seven (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (nr : ¬ Round Ω Ψ) :
    ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ m.CorrectRows r ∧
      let A := Ord.Lead.system m.a m.b m.lam r
      (∀ s, A.rowR (Ord.jet m s) = 0 ∧ A.rowH (Ord.jet m s) (Ord.top m s) = 0) ∧
      ((Ord.Orbit m A ∧ (Ord.FreeArc (Pivot.k m) ∨ Ord.FreeArc (Ord.S m))) ∨
        ∃ pin : Pivot.PinneyCase m, Entry m r ∧ Normal m r ∧ ThroughSeven h pin r) := by
  obtain ⟨m,r,h,sec,rows,eq,alt⟩ := nonround_with_fourth ho he hq nr
  refine ⟨m,r,h,sec,rows,eq,?_⟩
  rcases alt with orb | ⟨pin,e,n,t⟩
  · exact .inl orb
  · exact .inr ⟨pin,e,n,(through_seven_iff n).mpr t⟩

theorem after_fourth_iff_fifth : LaurentAfterFourth ↔ FifthOnly := by
  refine ⟨fifth_of_after_fourth,?_⟩
  intro f O B p Ψ u ho he hq m r h sec rows pin ent n t
  have a := (through_seven_iff n).mpr t
  exact together a.2.1 (f O B p Ψ u ho he hq m r h sec rows pin ent n a)

theorem conjectureA_iff_fifth : QSR.Target.ConjectureA ↔
    (Ord.NoFreeOrbit Ord.Lead.system ∧ FifthOnly) ∧ SourceWitnesses := by
  rw [conjectureA_iff_after_fourth,after_fourth_iff_fifth]

theorem conjectureA_of_fifth (closed : Ord.NoFreeOrbit Ord.Lead.system)
    (permanent : FifthOnly) (geometry : DC.GeometryInput) : QSR.Target.ConjectureA :=
  conjectureA_of_after_fourth closed (after_fourth_iff_fifth.mpr permanent) geometry

end QSR.Integration
