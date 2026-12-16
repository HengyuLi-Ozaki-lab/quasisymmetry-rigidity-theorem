import Assembly8
import StepFour

/-! The physical quartic reconstruction on a permanent mark. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Source Set
open Ord.Lead.Perm Ord.Lead.Perm.Body

namespace Ord.Lead.Perm.Body.Step

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}
    {h : Ready u m} {pin : Pivot.PinneyCase m} {r : Remaining}

def ThroughFour (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) : Prop :=
  ThroughThree h pin r ∧ VanishFour h pin r ∧ TestFour h pin r ∧
  ∃ (l : Fin 5 → ℝ) (F V G : ℝ → Jets),
    Measured h pin r l F V G ∧ MatchThree h pin r l F V G ∧ Agrees 2 (fourth h pin r) F V G

theorem through_four_iff : ThroughFour h pin r ↔ ThroughThree h pin r := by
  refine ⟨And.left,fun a => ?_⟩
  obtain ⟨l,F,V,G,b,e⟩ := a.2.2.2
  exact ⟨a,fourth_vanish b e,fourth_test b e,l,F,V,G,b,e,fourth_agrees b e⟩

theorem permanent_fourth (ready : Ready u m) (caseP : Pivot.PinneyCase m)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    ∃ r : Remaining, m.Sections u p r ∧ m.CorrectRows r ∧ Entry m r ∧ Normal m r ∧
      ThroughFour ready caseP r := by
  obtain ⟨r,sec,rows,ent,n,a⟩ := permanent_cubic ready caseP ho he hq
  exact ⟨r,sec,rows,ent,n,through_four_iff.mpr a⟩

end Ord.Lead.Perm.Body.Step

open Ord.Lead.Perm.Body.Step

theorem nonround_with_fourth {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (nr : ¬ Round Ω Ψ) :
    ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ m.CorrectRows r ∧
      let A := Ord.Lead.system m.a m.b m.lam r
      (∀ s, A.rowR (Ord.jet m s) = 0 ∧ A.rowH (Ord.jet m s) (Ord.top m s) = 0) ∧
      ((Ord.Orbit m A ∧ (Ord.FreeArc (Pivot.k m) ∨ Ord.FreeArc (Ord.S m))) ∨
        ∃ pin : Pivot.PinneyCase m, Entry m r ∧ Normal m r ∧ ThroughFour h pin r) := by
  obtain ⟨m,r,h,sec,rows,eq,alt⟩ := nonround_with_cubic ho he hq nr
  refine ⟨m,r,h,sec,rows,eq,?_⟩
  rcases alt with orb | ⟨pin,e,n,t⟩
  · exact .inl orb
  · exact .inr ⟨pin,e,n,through_four_iff.mpr t⟩

def LaurentAfterFourth : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r → m.CorrectRows r →
    ∀ pin : Pivot.PinneyCase m, Entry m r → Normal m r → ThroughFour h pin r →
    ∃ v : PinCert.Free, PinCert.Laurent (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) v

theorem after_cubic_iff_after_fourth : LaurentAfterCubic ↔ LaurentAfterFourth := by
  constructor
  · intro h O B p f u ho he hq m r ready sec rows pin ent n a
    exact h O B p f u ho he hq m r ready sec rows pin ent n a.1
  · intro h O B p f u ho he hq m r ready sec rows pin ent n a
    exact h O B p f u ho he hq m r ready sec rows pin ent n (through_four_iff.mpr a)

theorem conjectureA_iff_after_fourth : QSR.Target.ConjectureA ↔
    (Ord.NoFreeOrbit Ord.Lead.system ∧ LaurentAfterFourth) ∧ SourceWitnesses := by
  rw [conjectureA_iff_after_cubic,after_cubic_iff_after_fourth]

theorem conjectureA_of_after_fourth (closed : Ord.NoFreeOrbit Ord.Lead.system)
    (permanent : LaurentAfterFourth) (geometry : DC.GeometryInput) : QSR.Target.ConjectureA :=
  conjectureA_of_after_cubic closed (after_cubic_iff_after_fourth.mpr permanent) geometry

end QSR.Integration
