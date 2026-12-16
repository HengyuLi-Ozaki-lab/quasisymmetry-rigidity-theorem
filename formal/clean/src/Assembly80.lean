import Assembly79
import Select80
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
open Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def CenterFailure80 (i : Fin 7) (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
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
        (IsAlgebraic ℂ (Third.k h) ∧ FastTwo h (W h) (U h))) ∧ Selected80 h i

theorem field_iff_general80 : FieldFailure Ω B p Ψ u ↔
    ∃ i : Fin 7, CenterFailure80 i Ω B p Ψ u := by
  constructor
  · intro failure
    obtain ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,nv,ni,ap,st,rf,el,di,bd,c3,c2⟩ :=
      field_iff_general79.mp failure
    obtain ⟨i,sel⟩ := select80 h bd (measured_split79 h r rows f mf)
    exact ⟨i,m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,nv,ni,ap,st,rf,el,di,bd,c3,c2,sel⟩
  · rintro ⟨_,m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad,_⟩
    exact ⟨m,r,h,sec,rows,idn,eq,per,f,mf,alts,rad⟩

def Witness80 (i : Fin 7) : Prop :=
  ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ CenterFailure80 i Ω B p ψ u

theorem counterexample_iff_general80 : (¬ QSR.Target.ConjectureA) ↔
    ∃ i : Fin 7, Witness80 i := by
  rw [counterexample_iff_field]
  constructor
  · rintro ⟨Ω,B,p,ψ,u,dom,eq,qs,bad⟩
    obtain ⟨i,c⟩ := field_iff_general80.mp bad
    exact ⟨i,Ω,B,p,ψ,u,dom,eq,qs,c⟩
  rintro ⟨i,Ω,B,p,ψ,u,dom,eq,qs,c⟩
  exact ⟨Ω,B,p,ψ,u,dom,eq,qs,field_iff_general80.mpr ⟨i,c⟩⟩

def Exclusions80 : Prop :=
  ¬ Witness80 0 ∧ ¬ Witness80 1 ∧ ¬ Witness80 2 ∧ ¬ Witness80 3 ∧
  ¬ Witness80 4 ∧ ¬ Witness80 5 ∧ ¬ Witness80 6

theorem conjectureA_iff_exclusions80 : QSR.Target.ConjectureA ↔ Exclusions80 := by
  constructor
  · intro A
    have no (i : Fin 7) (w : Witness80 i) : False :=
      counterexample_iff_general80.mpr ⟨i,w⟩ A
    exact ⟨no 0,no 1,no 2,no 3,no 4,no 5,no 6⟩
  rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩
  by_contra bad
  obtain ⟨i,hi⟩ := counterexample_iff_general80.mp bad
  fin_cases i
  · exact h0 hi
  · exact h1 hi
  · exact h2 hi
  · exact h3 hi
  · exact h4 hi
  · exact h5 hi
  · exact h6 hi

end QSR.Integration
