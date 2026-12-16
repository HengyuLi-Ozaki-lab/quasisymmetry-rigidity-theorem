import JointCases153
import EndsN1q
import FinalW0n

/-! One physical realization, with its actual mark and section data.
The two implications use A93 and A1/A25 respectively. -/
noncomputable section

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 15400000
set_option maxRecDepth 16000

def Cases154 {Ω : Set V} {B u : Target.Field} {ψ : Scalar}
    {m : Mark Ω B ψ} (h : Ready u m) (r : Remaining) : Prop :=
  (Selected80 h 0 ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ PoleDataW0 h ∧
      Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧ Bounded0i h ∧ EndsW0j h ∧ BoundsW0k h ∧ PeakW0l h r ∧ ForcedW0m h r ∧ Ends0N1p h ∧ Ends0N1q h) ∨
  (Selected80 h 1 ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧
      CurvatureTwo h ∧ PoleW1g h ∧ ScaleW1h h ∧ EndW1i h ∧ EndsW1o h ∧ Ends1N1p h ∧ Ends1N1q h) ∨
  (Selected80 h 2 ∧ ScreenIntegral2k h r) ∨
  (Selected80 h 4 ∧ SurvivingW4g h r)

def Realized154 : Prop :=
  ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
      m.Sections u p r ∧ FieldRows h r ∧ FourN.readW0n h r rawF2W0n = 0 ∧ Cases154 h r

theorem counterexample_iff_cases154 : (¬ QSR.Target.ConjectureA) ↔ Realized154 := by
  constructor
  · intro bad
    obtain ⟨i,hi,w⟩ := counterexample_iff_general93.mp bad
    rcases hi with rfl | rfl | rfl | rfl
    · obtain ⟨Ω,B,p,ψ,u,dom,eq,qs,m,r,h,sec,rows,per,d,pole,tk,tw,b,e,q,peak,forced⟩ := witnessFree0m w
      have sel : Selected80 h 0 := .inl ⟨rfl,le_of_eq d⟩
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inl ⟨sel,per,d,pole,tk,tw,b,e,q,peak,forced,ends0N1p r rows e,ends0N1q r rows e⟩⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,tk,tw,c⟩ := witness_independentW1f w
      have b := poleW1g h r rows tw c
      have e := endW1i h r rows c b
      have test : TestHW1j h := by
        intro O η R g co C sq bad mL z vz
        exact headHW1j r rows g co sq bad mL vz
      have j := endsW1j r rows test e
      have out := endsW1o r rows tw b (endsW1n r rows j)
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inr (.inl ⟨sel,tk,tw,c,b,
        scaleW1h h r rows b,e,out,ends1N1p r rows c out,ends1N1q r rows c out⟩)⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,s⟩ := witness_integral2k w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inr (.inr (.inl ⟨sel,s⟩))⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,rest⟩ := witness_fourW4g w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inr (.inr (.inr rest))⟩
  · rintro ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,_⟩ claim
    have out := claim Ω B p dom eq ⟨ψ,u,qs⟩
    exact (nonround_iff_ready dom eq qs).mpr ⟨m,h⟩ ((output_iff_round dom eq qs).mp out)

theorem conjectureA_iff_no_cases154 : QSR.Target.ConjectureA ↔ ¬ Realized154 := by
  rw [← counterexample_iff_cases154,not_not]

end QSR.Integration





