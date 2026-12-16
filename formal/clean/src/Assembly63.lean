import Measured63
/-! The four equations and both candidate types at every normalized four-dimensional place. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

def General63 : Prop :=
  ∃ O : ValuationSubring K, GeneralCenter h O ∧
    ∀ (c : FastChart O (fastU h) (fastV h)) (d : JerkChart O ((c.e:K)^2*fastT h)),
      At63 h r c d

theorem general_four63 (f : Fiber δ (k h) (j h)) (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (four : Algebra.trdeg ℂ (intrinsic h) = 4) : General63 h r := by
  obtain ⟨O,cen⟩ := measured_general h r f rows mf four.ge
  let p : FirstCenter h O := ⟨cen.base,cen.nonzero,cen.curv,cen.shear,cen.small,cen.rate⟩
  exact ⟨O,cen,fun c d => measured_at63 h r p c d rows⟩


end QSR.Integration.Ord.AxisField.Fast

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def CenterFailure63 (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ FieldRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      ¬ Lower.VelocityThree h ∧
      (Algebra.trdeg ℂ (intrinsic h) = 3 → Lower.CurvatureThree h) ∧
      f.AlgebraicPair ∧ Algebra.trdeg ℂ (intrinsic h) ≤ 4 ∧ intrinsic h = L h 2 ∧
      (Algebra.trdeg ℂ (intrinsic h) = 4 → Fast.General63 h r)

theorem field_iff_general63 : FieldFailure Ω B p Ψ u ↔ CenterFailure63 Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad⟩
    obtain ⟨pair,bound,stable⟩ := Fast.measured_four_bound h r f rows mf
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,Lower.no_velocity h r rows,
      Lower.curvature_three h r rows f mf,pair,bound,stable,Fast.general_four63 h r f rows mf⟩
  · rintro ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,_⟩
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad⟩

theorem counterexample_iff_general63 : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ CenterFailure63 Ω B p ψ u := by
  rw [counterexample_iff_field]
  simp only [field_iff_general63]

end QSR.Integration
