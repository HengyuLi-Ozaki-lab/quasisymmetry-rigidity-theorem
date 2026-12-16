import Assembly25
import Physical27

/-! The valuation bound is a necessary condition at original quantifiers.
The higher row certificate is used only in a conditional dimension result. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def RadialFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ m.CorrectRows r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f

theorem measured_iff_radial : MarkedFailure Ω B p Ψ u ↔ RadialFailure Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts⟩
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,measured_radial h idn (fun s => (eq s).1) mf⟩
  · rintro ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,_⟩
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts⟩

theorem failure_iff_radial (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) :
    (¬ ∃ χ U, StrongQS Ω B p χ U ∧ Killing Ω U) ↔ RadialFailure Ω B p Ψ u :=
  (failure_iff_measured ho he hq).trans measured_iff_radial

theorem counterexample_iff_radial : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ RadialFailure Ω B p ψ u := by
  rw [counterexample_iff_measured]
  simp only [measured_iff_radial]

end QSR.Integration
