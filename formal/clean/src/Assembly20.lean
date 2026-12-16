import FinalReductions
import Assembly19

/-! Physical counterexample alternatives and the two remaining tasks.
All quantifiers in the exact target refer to the original fields. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def MarkedFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ m.CorrectRows r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f

theorem nonround_iff_measured (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) :
    ¬ Round Ω Ψ ↔ MarkedFailure Ω B p Ψ u := by
  constructor
  · intro nr
    obtain ⟨m,r,h,sec,rows,idn,eq,P,t,uniq⟩ := nonround_seven ho he hq nr
    exact ⟨m,r,h,sec,rows,idn,eq,⟨P,t,uniq⟩,measured_alternatives h rows t.trajectory⟩
  · rintro ⟨m,_⟩ rd
    exact (round_iff_no_mark ho he hq).mp rd ⟨m⟩

def ClosedWitness (Ω : Set V) (B : Target.Field) (p : Scalar) :=
  ∃ χ U, StrongQS Ω B p χ U ∧ ∃ a c, Centered Ω χ a c ∧ QSR.Source.Fronts Ω B p χ a c

theorem output_iff_closed (ho : Domain Ω) (he : Equilibrium Ω B p) :
    (∃ χ U, StrongQS Ω B p χ U ∧ Killing Ω U) ↔ ClosedWitness Ω B p := by
  rw [output_iff_weighted_witness ho he]
  constructor
  · rintro ⟨χ,U,q,a,c,cent,h⟩
    exact ⟨χ,U,q,a,c,cent,Source.fronts_of_estimates ho he q h⟩
  · rintro ⟨χ,U,q,a,c,cent,h⟩
    exact ⟨χ,U,q,a,c,cent,Source.estimates_of_fronts ho he q h⟩

theorem failure_iff (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    (¬ ∃ χ U, StrongQS Ω B p χ U ∧ Killing Ω U) ↔
      MarkedFailure Ω B p Ψ u ∨ (Round Ω Ψ ∧ ¬ ClosedWitness Ω B p) := by
  rw [← nonround_iff_measured ho he hq,← output_iff_closed ho he]
  constructor
  · intro no
    by_cases rd : Round Ω Ψ
    · exact .inr ⟨rd,no⟩
    · exact .inl rd
  · rintro (nr|⟨_,no⟩)
    · rintro ⟨χ,U,out,hk⟩
      exact nr (killing_output_axis_is_circle ho he hq out hk)
    · exact no

theorem counterexample_iff : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p Ψ u ∧
      (MarkedFailure Ω B p Ψ u ∨ (Round Ω Ψ ∧ ¬ ClosedWitness Ω B p)) := by
  constructor
  · intro no
    by_contra absent
    apply no
    rintro O F P d e ⟨ψ,v,q⟩
    by_contra fail
    exact absent ⟨O,F,P,ψ,v,d,e,q,(failure_iff d e q).mp fail⟩
  · rintro ⟨O,F,P,ψ,v,d,e,q,t⟩ claim
    exact (failure_iff d e q).mpr t (claim O F P d e ⟨ψ,v,q⟩)

theorem axis_iff_branches : Axis ↔ NoBranches :=
  axis_iff_no_free.trans no_branches_iff.symm

theorem conjectureA_iff_branches : QSR.Target.ConjectureA ↔
    NoBranches ∧ QSR.Source.SourceWitnesses := by
  rw [no_branches_iff,conjectureA_iff_no_free]

theorem conjectureA_of_branches (ordinary : NoBranches) (transport : DC.FrontTransport) :
    QSR.Target.ConjectureA :=
  conjectureA_of_no_free (no_branches_iff.mp ordinary) (DC.geometry_of_front transport)

end QSR.Integration
