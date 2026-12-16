import Slices
import Pivot
import Estimate

/-! Exact logical interface. None of the four remaining obligations is
declared as an axiom. The forward implication of the equivalence uses
nonexistence of nonround inputs and is not a way to discharge them. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor QSR.Physical QSR.Source
open Set

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def Mark.Sections (m : Mark Ω B Ψ) (u : Target.Field) (p : Scalar) (r : Remaining) : Prop :=
  ∃ (c q e : ℝ) (P C : ℝ → ℝ) (F : Z → V) (A : m.interval → Axes) (l : Fin 5 → ℝ)
    (x : Position ℝ m.interval 2) (y : Position ℝ m.interval 3) (z : Position ℝ m.interval 4),
    q^2 = m.h ∧ Profiles (m.params r) c q e P C ∧
    ∀ i : m.interval, F (i.val,0) = m.path i.val ∧
      SectionData Ω B u p Ψ (m.params r) l (immersion (m.params r) x y z)
        c q e P C i i.val (A i) F

def Mark.CorrectRows (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
  six (frame (m.params r)) (completeLayers (m.params r))

theorem Mark.rows_of_sections (m : Mark Ω B Ψ) (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) {r : Remaining} (h : m.Sections u p r) : m.CorrectRows r := by
  obtain ⟨c,q,e,P,C,F,A,l,x,y,z,_,profiles,sec⟩ := h
  have zero : ∀ s, (m.params r).D 0 s = 0 := fun s => by
    change m.D 0 s = 0
    simpa using m.D_restrict (fun _ => (0:ℝ)) s
  exact (six_of_disks (fun s => (sec s).2.disk ho he hq profiles)
    zero m.a_ne (fun s => (m.k_pos r s).ne')).2.2.2

def SectionLift : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    (∃ m : Mark Ω B Ψ, Ready u m) →
    ∃ (m : Mark Ω B Ψ) (r : Remaining), Ready u m ∧ m.Sections u p r

def ExcludeOrdinary : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining), Ready u m → m.Sections u p r → m.CorrectRows r →
    (∃ s, Pivot.Ordinary m s) →
    (∀ K : Set ℝ, IsCompact K → {s ∈ K | ¬ Pivot.Ordinary m s}.Finite) → False

def ExcludePinney : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining), Ready u m → m.Sections u p r → m.CorrectRows r →
    Pivot.PinneyCase m → False

theorem noReady_iff_sections : NoReady ↔ SectionLift ∧ ExcludeOrdinary ∧ ExcludePinney := by
  constructor
  · intro none
    refine ⟨?_,?_,?_⟩
    · rintro O F P f v ho he hq ⟨m,r⟩
      exact (none O F P f v ho he hq m r).elim
    · intro O F P f v ho he hq m _ r
      exact (none O F P f v ho he hq m r).elim
    · intro O F P f v ho he hq m _ r
      exact (none O F P f v ho he hq m r).elim
  · rintro ⟨lift,ordinary,pinney⟩ O F P f v ho he hq m₀ r₀
    obtain ⟨m,r,ready,g⟩ := lift O F P f v ho he hq ⟨m₀,r₀⟩
    have rows := m.rows_of_sections ho he hq g
    rcases Pivot.dichotomy ready ho he hq with ⟨ord,fin⟩|deg
    · exact ordinary O F P f v ho he hq m r ready g rows ord fin
    · exact pinney O F P f v ho he hq m r ready g rows deg

theorem conjectureA_iff_sections_sources : ConjectureA ↔
    (SectionLift ∧ ExcludeOrdinary ∧ ExcludePinney) ∧ SourceWitnesses := by
  rw [conjectureA_iff_periodic_and_weighted,noReady_iff_sections,witnesses_iff]

theorem conjectureA_of_sections_sources (lift : SectionLift) (ordinary : ExcludeOrdinary)
    (pinney : ExcludePinney) (estimate : SourceInput) : ConjectureA :=
  conjectureA_iff_sections_sources.mpr ⟨⟨lift,ordinary,pinney⟩,
    witnesses_iff.mp (weightedWitnesses_of_collarBound (collarBound_of_source estimate))⟩

end QSR.Integration
