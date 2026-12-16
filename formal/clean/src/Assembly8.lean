import BodyStages
import BodyCheckRV
import BodyCheckPair
import BodyCurl0
import BodyCurl1
import BodyCurl2

/-! The physical permanent branch through cubic order, including all profile
substitutions. No check of a Laurent table is assumed here. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Source Set
open Ord.Lead.Perm

namespace Ord.Lead.Perm.Body

theorem verified : TrialIdentities := by
  intro p q w l a
  exact ⟨verify_rad p q w l a,verify_pair p q w l a,verify_vol p q w l a,
    curl_test1 p q w l a,curl_test0 p q w l a,curl_test2 p q w l a⟩

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}
  {h : Ready u m} {pin : Pivot.PinneyCase m} {r : Remaining}
  {l : Fin 5 → ℝ} {F V G : ℝ → Jets}

theorem actual_cubic (a : Measured h pin r l F V G) (e : Normal m r) :
    Cubic.Vanish m (profile m r) ∧
    Cubic.Solved (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (profile m r) ∧
    RawCubic m r ∧ MatchThree h pin r l F V G := by
  have v := vanish_of_check a e verified
  have solved := (Cubic.profile_iff pin (profile m r)).mp v
  exact ⟨v,solved,raw_cubic solved,match_of_checks a e verified⟩

def ThroughThree (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) : Prop :=
  Cubic.Vanish m (profile m r) ∧
  Cubic.Solved (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (profile m r) ∧
  RawCubic m r ∧
  ∃ (l : Fin 5 → ℝ) (F V G : ℝ → Jets), Measured h pin r l F V G ∧ MatchThree h pin r l F V G

theorem permanent_cubic (ready : Ready u m) (caseP : Pivot.PinneyCase m)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    ∃ r : Remaining, m.Sections u p r ∧ m.CorrectRows r ∧ Entry m r ∧ Normal m r ∧
      ThroughThree ready caseP r := by
  obtain ⟨r,sec,rows,ent,n,l,F,V,G,a⟩ := physical ready caseP ho he hq
  obtain ⟨v,solved,raw,matched⟩ := actual_cubic a n
  exact ⟨r,sec,rows,ent,n,v,solved,raw,l,F,V,G,a,matched⟩

end Ord.Lead.Perm.Body

open Ord.Lead.Perm.Body

theorem nonround_with_cubic {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (nr : ¬ Round Ω Ψ) :
    ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ m.CorrectRows r ∧
      let A := Ord.Lead.system m.a m.b m.lam r
      (∀ s, A.rowR (Ord.jet m s) = 0 ∧ A.rowH (Ord.jet m s) (Ord.top m s) = 0) ∧
      ((Ord.Orbit m A ∧ (Ord.FreeArc (Pivot.k m) ∨ Ord.FreeArc (Ord.S m))) ∨
        ∃ pin : Pivot.PinneyCase m, Entry m r ∧ Normal m r ∧ ThroughThree h pin r) := by
  obtain ⟨m,r,h,sec,rows,eq,alt⟩ := Ord.Lead.nonround_orbit ho he hq nr
  rcases alt with orb | pin
  · exact ⟨m,r,h,sec,rows,eq,.inl orb⟩
  · obtain ⟨r',sec',rows',ent,n,three⟩ := permanent_cubic h pin ho he hq
    exact ⟨m,r',h,sec',rows',Ord.Lead.necessary h rows',.inr ⟨pin,ent,n,three⟩⟩

def LaurentAfterCubic : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r → m.CorrectRows r →
    ∀ pin : Pivot.PinneyCase m, Entry m r → Normal m r → ThroughThree h pin r →
    ∃ v : PinCert.Free, PinCert.Laurent (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) v

/-- The Laurent conclusion depends on m alone, so the same mark with
freshly calibrated constants can be used in the reverse implication. -/
theorem after_entry_iff_after_cubic : LaurentAfterEntry ↔ LaurentAfterCubic := by
  constructor
  · intro h O B p f u ho he hq m r ready sec rows pin ent n _
    exact h O B p f u ho he hq m r ready sec rows pin ent n
  · intro h O B p f u ho he hq m _ ready _ _ pin _ _
    obtain ⟨r,sec,rows,ent,n,a⟩ := permanent_cubic ready pin ho he hq
    exact h O B p f u ho he hq m r ready sec rows pin ent n a

theorem conjectureA_iff_after_cubic : QSR.Target.ConjectureA ↔
    (Ord.NoFreeOrbit Ord.Lead.system ∧ LaurentAfterCubic) ∧ SourceWitnesses := by
  rw [conjectureA_iff_after_entry,after_entry_iff_after_cubic]

theorem conjectureA_of_after_cubic (closed : Ord.NoFreeOrbit Ord.Lead.system)
    (permanent : LaurentAfterCubic) (geometry : DC.GeometryInput) : QSR.Target.ConjectureA :=
  conjectureA_of_after_entry closed (after_entry_iff_after_cubic.mpr permanent) geometry

end QSR.Integration
