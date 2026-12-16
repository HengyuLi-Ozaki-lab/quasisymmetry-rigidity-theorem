import Assembly65
import Close66
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))

theorem no_general_center66 (rows : FieldRows h r) : ¬ GeneralCenter h O := by
  intro cen
  obtain ⟨c⟩ := choose_fast_chart O (fastU h) (fastV h)
  have pc : FirstCenter h O := ⟨cen.base,cen.nonzero,cen.curv,cen.shear,cen.small,cen.rate⟩
  exact finite_impossible65 h r c cen rows (only_finite66 h r pc c rows)

theorem not_independent66 (rows : FieldRows h r) : ¬ BaseIndependent h := by
  intro free
  obtain ⟨O,cen⟩ := general_center h free
  exact no_general_center66 h r rows cen

theorem measured_three_bound (f : Fiber δ (k h) (j h)) (rows : FieldRows h r)
    (mf : MeasuredFiber h f) :
    f.AlgebraicPair ∧ intrinsic h = L h 2 ∧ L h 2 = f.radialField ∧ f.ell ∈ L h 2 ∧
    Algebra.trdeg ℂ (intrinsic h) = Algebra.trdeg ℂ (L h 1) ∧
    Algebra.trdeg ℂ (intrinsic h) ≤ 3 :=
  dependent_closed h r f rows mf (not_independent66 h r rows)

end QSR.Integration.Ord.AxisField.Fast

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
open Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def CenterFailure66 (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ FieldRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      ¬ VelocityThree h ∧ ¬ BaseIndependent h ∧
      f.AlgebraicPair ∧ intrinsic h = L h 2 ∧ L h 2 = f.radialField ∧ f.ell ∈ L h 2 ∧
      Algebra.trdeg ℂ (intrinsic h) = Algebra.trdeg ℂ (L h 1) ∧
      Algebra.trdeg ℂ (intrinsic h) ≤ 3 ∧
      (Algebra.trdeg ℂ (intrinsic h) = 3 → CurvatureThree h) ∧
      (Algebra.trdeg ℂ (intrinsic h) = 2 →
        CurvatureTwo h ∨
        (Transcendental ℂ (Third.k h) ∧
          IsAlgebraic (IntermediateField.adjoin ℂ ({Third.k h} : Set K)) (W h) ∧ FastTwo h (Third.k h) (X h)) ∨
        (IsAlgebraic ℂ (Third.k h) ∧ FastTwo h (W h) (U h)))

theorem field_iff_general66 : FieldFailure Ω B p Ψ u ↔ CenterFailure66 Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad⟩
    obtain ⟨pair,stable,re,ell,dim,bound⟩ := Fast.measured_three_bound h r f rows mf
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,no_velocity h r rows,
      Fast.not_independent66 h r rows,pair,stable,re,ell,dim,bound,
      curvature_three h r rows f mf,two_places h r f rows mf⟩
  · rintro ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,_⟩
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad⟩

theorem counterexample_iff_general66 : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ CenterFailure66 Ω B p ψ u := by
  rw [counterexample_iff_field]
  simp only [field_iff_general66]

end QSR.Integration
