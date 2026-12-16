import JointCases151
import FinalN1o
import FinalW0m
import Integral2k
import FinalW4e

/-! One physical realization, with its actual mark and section data.
The two implications use A93 and A1/A25 respectively. -/
noncomputable section

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 15200000
set_option maxRecDepth 16000

def Cases152 {Ω : Set V} {B u : Target.Field} {ψ : Scalar}
    {m : Mark Ω B ψ} (h : Ready u m) (r : Remaining) : Prop :=
  (Selected80 h 0 ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ PoleDataW0 h ∧
      Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧ Bounded0i h ∧ EndsW0j h ∧ BoundsW0k h ∧ PeakW0l h r ∧ ForcedW0m h r) ∨
  (Selected80 h 1 ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧
      CurvatureTwo h ∧ PoleW1g h ∧ ScaleW1h h ∧ EndW1i h ∧ EndsW1o h) ∨
  (Selected80 h 2 ∧ ScreenIntegral2k h r) ∨
  (Selected80 h 4 ∧ SurvivingW4e h r)

def Realized152 : Prop :=
  ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
      m.Sections u p r ∧ FieldRows h r ∧ Cases152 h r

theorem counterexample_iff_cases152 : (¬ QSR.Target.ConjectureA) ↔ Realized152 := by
  constructor
  · intro bad
    obtain ⟨i,hi,w⟩ := counterexample_iff_general93.mp bad
    rcases hi with rfl | rfl | rfl | rfl
    · obtain ⟨Ω,B,p,ψ,u,dom,eq,qs,m,r,h,sec,rows,per,d,pole,obs⟩ := witnessFree0m w
      have sel : Selected80 h 0 := .inl ⟨rfl,le_of_eq d⟩
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,.inl ⟨sel,per,d,pole,obs⟩⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,tk,tw,c⟩ := witness_independentW1f w
      have b := poleW1g h r rows tw c
      have e := endW1i h r rows c b
      have test : TestHW1j h := by
        intro O η R g co C sq bad mL z vz
        exact headHW1j r rows g co sq bad mL vz
      have j := endsW1j r rows test e
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,.inr (.inl ⟨sel,tk,tw,c,b,
        scaleW1h h r rows b,e,endsW1o r rows tw b (endsW1n r rows j)⟩)⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,s⟩ := witness_integral2k w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,.inr (.inr (.inl ⟨sel,s⟩))⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,rest⟩ := witness_fourW4e w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,.inr (.inr (.inr rest))⟩
  · rintro ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,_⟩ claim
    have out := claim Ω B p dom eq ⟨ψ,u,qs⟩
    exact (nonround_iff_ready dom eq qs).mpr ⟨m,h⟩ ((output_iff_round dom eq qs).mp out)

theorem conjectureA_iff_no_cases152 : QSR.Target.ConjectureA ↔ ¬ Realized152 := by
  rw [← counterexample_iff_cases152,not_not]

end QSR.Integration




