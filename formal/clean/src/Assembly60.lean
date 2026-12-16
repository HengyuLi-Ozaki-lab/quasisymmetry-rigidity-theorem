import Finish60
/-! An exact reformulation in the original quantifiers, with intrinsic
transcendence degree at most four and no velocity alternative. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def FourFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ FieldRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      ¬ Lower.VelocityThree h ∧
      (Algebra.trdeg ℂ (intrinsic h) = 3 → Lower.CurvatureThree h) ∧
      f.AlgebraicPair ∧ Algebra.trdeg ℂ (intrinsic h) ≤ 4 ∧ intrinsic h = L h 2

theorem field_iff_four_center : FieldFailure Ω B p Ψ u ↔ FourFailure Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad⟩
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,Lower.no_velocity h r rows,
      Lower.curvature_three h r rows f mf,Fast.measured_four_bound h r f rows mf⟩
  · rintro ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,_⟩
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad⟩

theorem counterexample_iff_four_center : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ FourFailure Ω B p ψ u := by
  rw [counterexample_iff_field]
  simp only [field_iff_four_center]

end QSR.Integration
