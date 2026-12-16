import PinFirst

/-! Restrict the remaining Laurent test to parameters passing the exact
physical entry test. No assumption of this test is added to the target. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Source Set
open Ord.Lead.Perm

theorem permanent_entry {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    {m : Mark Ω B Ψ} {r : Remaining} (h : Ready u m) (rows : m.CorrectRows r)
    (pin : Pivot.PinneyCase m) : Entry m r ∧ Normal m r := by
  have z := (Ord.corrected_zero m rows).1
  exact ⟨(entry_iff h pin ho he hq r).mp z,normal_of_R h pin ho he hq z⟩

theorem nonround_with_entry {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (nr : ¬ Round Ω Ψ) :
    ∃ (m : Mark Ω B Ψ) (r : Remaining), Ready u m ∧ m.Sections u p r ∧ m.CorrectRows r ∧
      let A := Ord.Lead.system m.a m.b m.lam r
      (∀ s, A.rowR (Ord.jet m s) = 0 ∧ A.rowH (Ord.jet m s) (Ord.top m s) = 0) ∧
      ((Ord.Orbit m A ∧ (Ord.FreeArc (Pivot.k m) ∨ Ord.FreeArc (Ord.S m))) ∨
        (Pivot.PinneyCase m ∧ Entry m r ∧ Normal m r)) := by
  obtain ⟨m,r,h,sec,rows,eq,alt⟩ := Ord.Lead.nonround_orbit ho he hq nr
  refine ⟨m,r,h,sec,rows,eq,?_⟩
  exact alt.imp_right fun pin => ⟨pin,permanent_entry ho he hq h rows pin⟩

def LaurentAfterEntry : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining), Ready u m → m.Sections u p r → m.CorrectRows r →
    Pivot.PinneyCase m → Entry m r → Normal m r →
    ∃ v : PinCert.Free, PinCert.Laurent (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) v

theorem laurent_iff_after_entry : PinneyLaurent ↔ LaurentAfterEntry := by
  constructor
  · intro h O B p f u ho he hq m r ready sec rows pin _ _
    exact h O B p f u ho he hq m r ready sec rows pin
  · intro h O B p f u ho he hq m r ready sec rows pin
    obtain ⟨raw,norm⟩ := permanent_entry ho he hq ready rows pin
    exact h O B p f u ho he hq m r ready sec rows pin raw norm

theorem conjectureA_iff_after_entry : QSR.Target.ConjectureA ↔
    (Ord.NoFreeOrbit Ord.Lead.system ∧ LaurentAfterEntry) ∧ SourceWitnesses := by
  rw [conjectureA_iff_three,laurent_iff_after_entry]

theorem conjectureA_of_after_entry (closed : Ord.NoFreeOrbit Ord.Lead.system)
    (permanent : LaurentAfterEntry) (geometry : DC.GeometryInput) : QSR.Target.ConjectureA :=
  conjectureA_of_three closed (laurent_iff_after_entry.mpr permanent) geometry

end QSR.Integration
