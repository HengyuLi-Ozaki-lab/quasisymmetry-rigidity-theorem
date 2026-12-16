import Assembly20
import Assembly22

/-! Closed-domain witnesses on the remaining zero-pairing fronts.
Replacement witnesses range over all strong pairs for the same equilibrium. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData Ord QSR.DC QSR.DC.Rate
open QSR.TransverseFlux QSR.GradedFront QSR.Source QSR.Collar
open QSR.FrontCramer QSR.OuterPairing Set
variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar}

def ZeroWitness (Ω : Set V) (B : Target.Field) (p : Scalar) : Prop :=
  ∃ χ U, StrongQS Ω B p χ U ∧ ∃ a o, Centered Ω χ a o ∧ ZeroFronts Ω B U p χ a o

def ZeroWitnesses : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u → Round Ω ψ → ZeroWitness Ω B p

theorem closed_iff_zero (ho : Domain Ω) (he : Equilibrium Ω B p) :
    ClosedWitness Ω B p ↔ ZeroWitness Ω B p := by
  constructor
  · rintro ⟨χ,U,q,a,c,cent,h⟩
    exact ⟨χ,U,q,a,c,cent,(fronts_iff_zero ho he q cent.1).mp h⟩
  · rintro ⟨χ,U,q,a,c,cent,h⟩
    exact ⟨χ,U,q,a,c,cent,(fronts_iff_zero ho he q cent.1).mpr h⟩

theorem output_iff_zero (ho : Domain Ω) (he : Equilibrium Ω B p) :
    (∃ χ U, StrongQS Ω B p χ U ∧ Killing Ω U) ↔ ZeroWitness Ω B p :=
  (output_iff_closed ho he).trans (closed_iff_zero ho he)

theorem output_of_no_zero_front (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) {a o : V} (cent : Centered Ω ψ a o)
    (nz : ∀ α w, LowerSide Ω B ψ a o α w → flatH Ω B ψ w →
      activeAtEveryPoint Ω B ψ w → ¬HasAngularProfile Ω B p ψ w → pairing B u w ≠ 0) :
    ∃ χ U, StrongQS Ω B p χ U ∧ Killing Ω U :=
  (output_iff_zero ho he).mpr ⟨ψ,u,hq,a,o,cent,fun α w side fl ac np z =>
    (nz α w side fl ac np z).elim⟩

def MissedZero (Ω : Set V) (B : Target.Field) (p : Scalar) : Prop :=
  ∀ (χ : Scalar) (U : Target.Field), StrongQS Ω B p χ U → ∀ a o, Centered Ω χ a o →
    ∃ α w, LowerSide Ω B χ a o α w ∧ flatH Ω B χ w ∧ activeAtEveryPoint Ω B χ w ∧
      ¬HasAngularProfile Ω B p χ w ∧ pairing B U w = 0 ∧
      ∃ (c : ℝ) (W : Set V), 1 ≤ c ∧ IsOpen W ∧ DC.level Ω χ w ⊆ W ∧
        (∀ y ∈ W, Controlled Ω B p χ c y) ∧ ¬Window W B p χ a o w

theorem missed_iff : ¬ZeroWitness Ω B p ↔ MissedZero Ω B p := by
  unfold ZeroWitness ZeroFronts MissedZero
  push_neg
  rfl

theorem counterexample_iff_zero : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
      (MarkedFailure Ω B p ψ u ∨ (Round Ω ψ ∧ MissedZero Ω B p)) := by
  rw [counterexample_iff]
  constructor
  · rintro ⟨O,F,P,f,v,d,e,q,h⟩
    rw [closed_iff_zero d e,missed_iff] at h
    exact ⟨O,F,P,f,v,d,e,q,h⟩
  · rintro ⟨O,F,P,f,v,d,e,q,h⟩
    exact ⟨O,F,P,f,v,d,e,q,by rwa [closed_iff_zero d e,missed_iff]⟩

theorem source_iff_zero_witnesses : SourceWitnesses ↔ ZeroWitnesses :=
  ⟨fun h O F P f v d e q rd => (closed_iff_zero d e).mp (h O F P f v d e q rd),
   fun h O F P f v d e q rd => (closed_iff_zero d e).mpr (h O F P f v d e q rd)⟩

theorem conjectureA_iff_zero : QSR.Target.ConjectureA ↔ NoBranches ∧ ZeroWitnesses := by
  rw [conjectureA_iff_branches,source_iff_zero_witnesses]

theorem conjectureA_of_zero (no : NoBranches) (zero : ZeroWindows) : QSR.Target.ConjectureA :=
  conjectureA_iff_branches.mpr ⟨no,witnesses_of_zero zero⟩

end QSR.Integration
