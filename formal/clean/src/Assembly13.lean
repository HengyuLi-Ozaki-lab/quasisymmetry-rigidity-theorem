import Assembly12
import FifthRad0
import FifthRad1
import FifthRad2
import FifthRad3
import FifthRad4
import FifthLon0
import FifthLon1
import FifthLon2
import FifthLon3
import FifthLon4
import FifthLon5
import FifthVol0
import FifthVol1
import FifthVol2
import FifthVol3
import FifthRot0
import FifthRot1
import FifthRot2
import FifthRot3
import FifthRot4

/-! Close the five remaining Laurent equations on a common physical mark.
No ordinary orbit or closed-domain output is assumed in the equivalences. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData

namespace Ord.Lead.Perm.Body.FiveJet
open Four

theorem verified20 : Remaining20 := by
  intro p z e g
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    interval_cases j
    · exact FiveJet.checkRad0 p z e g
    · exact FiveJet.checkRad1 p z e g
    · exact FiveJet.checkRad2 p z e g
    · exact FiveJet.checkRad3 p z e g
    · exact FiveJet.checkRad4 p z e g
  · intro j hj
    interval_cases j
    · exact FiveJet.checkLon0 p z e g
    · exact FiveJet.checkLon1 p z e g
    · exact FiveJet.checkLon2 p z e g
    · exact FiveJet.checkLon3 p z e g
    · exact FiveJet.checkLon4 p z e g
    · exact FiveJet.checkLon5 p z e g
  · intro j hj
    interval_cases j
    · exact FiveJet.checkVol0 p z e g
    · exact FiveJet.checkVol1 p z e g
    · exact FiveJet.checkVol2 p z e g
    · exact FiveJet.checkVol3 p z e g
  · intro j hj
    interval_cases j
    · exact FiveJet.checkRot0 p z e g
    · exact FiveJet.checkRot1 p z e g
    · exact FiveJet.checkRot2 p z e g
    · exact FiveJet.checkRot3 p z e g
    · exact FiveJet.checkRot4 p z e g

theorem projection_five : ProjectionFive := projection_of_twenty verified20

theorem no_permanent {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}
    (h : Ready u m) (pin : Pivot.PinneyCase m)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) : False :=
  no_permanent_of_twenty verified20 h pin ho he hq

end Ord.Lead.Perm.Body.FiveJet

open Ord.Lead.Perm.Body.FiveJet

theorem exclude_permanent : ExcludePinney := by
  intro Ω B p Ψ u ho he hq m r h _ _ pin
  exact no_permanent h pin ho he hq

/-- The implication is vacuous now. The physical obstruction is no_permanent. -/
theorem pinney_laurent : PinneyLaurent := permanent_iff.mp exclude_permanent

namespace Ord.Lead

theorem nonround_free {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) (nr : ¬ Round Ω Ψ) :
    ∃ (m : Mark Ω B Ψ) (r : Remaining), Ready u m ∧ m.Sections u p r ∧ m.CorrectRows r ∧
      let A := system m.a m.b m.lam r
      Identification m r A ∧
      (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
      Orbit m A ∧ (FreeArc (Pivot.k m) ∨ FreeArc (S m)) := by
  obtain ⟨m,r,h,sec,rows,eq,alt⟩ := nonround_orbit ho he hq nr
  rcases alt with run | pin
  · exact ⟨m,r,h,sec,rows,identify h r,eq,run⟩
  · exact (no_permanent h pin ho he hq).elim

end Ord.Lead

theorem axis_iff_no_free : Axis ↔ Ord.NoFreeOrbit Ord.Lead.system := by
  constructor
  · intro ax Ω B p Ψ u ho he hq m
    exact ((round_iff_no_mark ho he hq).mp (ax Ω B p Ψ u ho he hq) ⟨m⟩).elim
  · intro no Ω B p Ψ u ho he hq
    by_contra nr
    obtain ⟨m,r,h,sec,rows,ident,_,run,gen⟩ := Ord.Lead.nonround_free ho he hq nr
    exact no Ω B p Ψ u ho he hq m r h sec rows ident run gen

theorem conjectureA_iff_no_free : QSR.Target.ConjectureA ↔
    Ord.NoFreeOrbit Ord.Lead.system ∧ QSR.Source.SourceWitnesses :=
  conjectureA_iff_of_twenty verified20

theorem conjectureA_of_no_free (closed : Ord.NoFreeOrbit Ord.Lead.system)
    (geometry : DC.GeometryInput) : QSR.Target.ConjectureA :=
  conjectureA_of_twenty verified20 closed geometry

end QSR.Integration
