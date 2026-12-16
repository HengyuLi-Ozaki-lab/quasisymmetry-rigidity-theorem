import FiveRecover
import Assembly10

/-! The five remaining scalar obstructions now have a measured fifth jet,
an explicit lower jet and a universal comparison theorem. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Source Set
open Ord.Lead.Perm Ord.Lead.Perm.Body Ord.Lead.Perm.Body.Four Ord.Lead.Perm.Body.Step

namespace Ord.Lead.Perm.Body.Step
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}
    {h : Ready u m} {pin : Pivot.PinneyCase m} {r : Remaining}

def table4 (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) : Jets3 :=
  let z := high (normalized m r)
  let X := fun s => locF (atTime h pin s) z
  let Y := fun s => locV (atTime h pin s) z
  ⟨X,Y,fun s => magnetic (atTime h pin s) z (X s) (Y s)⟩

def Rebuilt5 (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining)
    (l : Fin 5 → ℝ) (a : ℝ) (d g : ℕ → ℝ) : Prop :=
  let D := table4 h pin r
  Vanish5 h pin r l a d g D ∧ Compare5 h pin r l a d g D ∧
    ∃ X Y Z, FifthData h pin r l a d g X Y Z ∧ Agrees 3 (fifth h pin r l a d g D) X Y Z

def ThroughFive (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) : Prop :=
  ThroughSeven h pin r ∧ Identified h pin r ∧
  ∃ l a, ∀ d, ∃ g, Rebuilt5 h pin r l a d g

theorem through_five (e : Normal m r) (t : ThroughFour h pin r)
    (f : ∃ l a, FifthRows h pin r l a) : ThroughFive h pin r := by
  obtain ⟨l,a,b⟩ := f
  have id := Four.identify e t
  refine ⟨(through_seven_iff e).mpr t,id,l,a,?_⟩
  intro d
  obtain ⟨g,X,Y,Z,eq⟩ := b d
  obtain ⟨k,v,c⟩ := eq.rebuild (D:=table4 h pin r) id.1
  exact ⟨g,v,c,X,Y,Z,eq,k⟩

theorem through_five_test (a : ThroughFive h pin r) :
    ∃ l b g, Rebuilt5 h pin r l b (desired5 (normalized m r) l) g := by
  obtain ⟨l,b,all⟩ := a.2.2
  exact ⟨l,b,all _⟩

theorem permanent_five (ready : Ready u m) (caseP : Pivot.PinneyCase m)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    ∃ r : Remaining, m.Sections u p r ∧ m.CorrectRows r ∧ Entry m r ∧ Normal m r ∧
      ThroughFive ready caseP r := by
  obtain ⟨r,sec,rows,ent,n,t,f⟩ := physical_five ready caseP ho he hq
  exact ⟨r,sec,rows,ent,n,through_five n t f⟩

end Ord.Lead.Perm.Body.Step

theorem nonround_with_five {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) (nr : ¬ Round Ω Ψ) :
    ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ m.CorrectRows r ∧
      let A := Ord.Lead.system m.a m.b m.lam r
      (∀ s, A.rowR (Ord.jet m s) = 0 ∧ A.rowH (Ord.jet m s) (Ord.top m s) = 0) ∧
      ((Ord.Orbit m A ∧ (Ord.FreeArc (Pivot.k m) ∨ Ord.FreeArc (Ord.S m))) ∨
        ∃ pin : Pivot.PinneyCase m, Entry m r ∧ Normal m r ∧ ThroughFive h pin r) := by
  obtain ⟨m,r,h,sec,rows,eq,alt⟩ := nonround_with_seven ho he hq nr
  rcases alt with orb | ⟨pin,_⟩
  · exact ⟨m,r,h,sec,rows,eq,.inl orb⟩
  · obtain ⟨r',sec',rows',ent,n,t⟩ := permanent_five h pin ho he hq
    exact ⟨m,r',h,sec',rows',Ord.Lead.necessary h rows',.inr ⟨pin,ent,n,t⟩⟩

def ProjectionFive : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r → m.CorrectRows r →
    ∀ pin : Pivot.PinneyCase m, Entry m r → Normal m r → ThroughFive h pin r →
    Five (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (high (normalized m r))

/-- The forward implication just forgets the new jet. In the reverse
direction the fifth projection is applied to freshly measured constants.
Use the impossibility certificate on that very instance, without ever
transferring its higher coefficients to an unrelated chart. -/
theorem fifth_iff_projection : FifthOnly ↔ ProjectionFive := by
  constructor
  · intro h O B p Ψ u ho he hq m r ready sec rows pin ent n t
    exact h O B p Ψ u ho he hq m r ready sec rows pin ent n t.1
  · intro h O B p Ψ u ho he hq m _ ready _ _ pin _ _ _
    obtain ⟨r,s,w,e,n,t⟩ := permanent_five ready pin ho he hq
    obtain ⟨v,all⟩ := together t.1.2.1 (h O B p Ψ u ho he hq m r ready s w pin e n t)
    exact (PinCert.no_modes pin.signs.1 pin.signs.2 all).elim

theorem conjectureA_iff_projection_five : QSR.Target.ConjectureA ↔
    (Ord.NoFreeOrbit Ord.Lead.system ∧ ProjectionFive) ∧ SourceWitnesses := by
  rw [conjectureA_iff_fifth,fifth_iff_projection]

theorem conjectureA_of_projection_five (closed : Ord.NoFreeOrbit Ord.Lead.system)
    (permanent : ProjectionFive) (geometry : DC.GeometryInput) : QSR.Target.ConjectureA :=
  conjectureA_of_fifth closed (fifth_iff_projection.mpr permanent) geometry

end QSR.Integration
