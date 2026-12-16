import Assembly78
import Limit79
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
open Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def CenterFailure79 (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧ FieldRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      ¬ VelocityThree h ∧ ¬ BaseIndependent h ∧
      f.AlgebraicPair ∧ intrinsic h = L h 2 ∧ L h 2 = f.radialField ∧ f.ell ∈ L h 2 ∧
      Algebra.trdeg ℂ (intrinsic h) = Algebra.trdeg ℂ (L h 1) ∧
      Algebra.trdeg ℂ (intrinsic h) ≤ 3 ∧
      (Algebra.trdeg ℂ (intrinsic h) = 3 → CurvatureThree h ∧ Pole67 h ∧ SingularPole68 h ∧ ScaledPole69 h ∧ Projected70 h ∧ Constrained71 h ∧ Ends72 h ∧ Reduced73 h ∧ Quadratic74 h ∧ Restricted75 h ∧ Moving76 h ∧ Growth77 h ∧ FastLimit78 h ∧ Split79 h) ∧
      (Algebra.trdeg ℂ (intrinsic h) = 2 →
        CurvatureTwo h ∨
        (Transcendental ℂ (Third.k h) ∧
          IsAlgebraic (IntermediateField.adjoin ℂ ({Third.k h} : Set K)) (W h) ∧ FastTwo h (Third.k h) (X h)) ∨
        (IsAlgebraic ℂ (Third.k h) ∧ FastTwo h (W h) (U h)))

theorem field_iff_general79 : FieldFailure Ω B p Ψ u ↔ CenterFailure79 Ω B p Ψ u := by
  constructor
  · intro failure
    obtain ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,nv,ni,ap,st,rf,el,di,bd,c3,c2⟩ :=
      field_iff_general78.mp failure
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,nv,ni,ap,st,rf,el,di,bd,
      fun rank => ⟨(c3 rank).1,(c3 rank).2.1,(c3 rank).2.2.1,(c3 rank).2.2.2.1,(c3 rank).2.2.2.2.1,(c3 rank).2.2.2.2.2.1,(c3 rank).2.2.2.2.2.2.1,(c3 rank).2.2.2.2.2.2.2.1,(c3 rank).2.2.2.2.2.2.2.2.1,(c3 rank).2.2.2.2.2.2.2.2.2.1,(c3 rank).2.2.2.2.2.2.2.2.2.2.1,(c3 rank).2.2.2.2.2.2.2.2.2.2.2.1,(c3 rank).2.2.2.2.2.2.2.2.2.2.2.2,measured_split79 h r rows f mf rank⟩,c2⟩
  · rintro ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,_⟩
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad⟩

theorem counterexample_iff_general79 : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ CenterFailure79 Ω B p ψ u := by
  rw [counterexample_iff_field]
  simp only [field_iff_general79]

end QSR.Integration
