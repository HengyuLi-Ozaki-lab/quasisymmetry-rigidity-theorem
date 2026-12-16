import JointCases143
import CubicW0g
import PoleW1g
import Final2g
import AssemblyW4a

/-! One physical realization, with its actual mark and section data.
The two implications use A93 and A1/A25 respectively. -/
noncomputable section

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000

def Cases144 {Ω : Set V} {B u : Target.Field} {ψ : Scalar}
    {m : Mark Ω B ψ} (h : Ready u m) (r : Remaining) : Prop :=
  (Selected80 h 0 ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ PoleDataW0 h ∧
      (IsAlgebraic ℂ (Third.k h) →
        Transcendental ℂ (U h) ∧ Cubic0g h r ∧
        (∃ (O : ValuationSubring K) (co : ConstantsIn O), U h ∉ O ∧ W h ∉ O ∧
          ∃ k₀ s : IsLocalRing.ResidueField O, Reduces O (Third.k h) k₀ ∧ k₀ ≠ 0 ∧
            Reduces O (U h/W h) s ∧ s ≠ 0 ∧
            (putConstant co (m.a:ℂ))^2+k₀^4*s^2=0) ∧
        (∀ (O : ValuationSubring K), ConstantsIn O → U h ∉ O → W h ∉ O) ∧
        (∀ (O : ValuationSubring K) (co : ConstantsIn O), Third.j h ∉ O →
          Principal0b h O co ∧ Profile0c h O ∧ Same0d h O ∧ Faces0e h O co ∧
          (U h ∉ O → Sharp0f h O co ∧ Sharp0g h r O co)))) ∨
  (Selected80 h 1 ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧
      CurvatureTwo h ∧ PoleW1g h) ∨
  (Selected80 h 2 ∧ Response2g h) ∨
  (Selected80 h 4 ∧ SurvivingW4a h r)

def Realized144 : Prop :=
  ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
      m.Sections u p r ∧ FieldRows h r ∧ Cases144 h r

theorem counterexample_iff_cases144 : (¬ QSR.Target.ConjectureA) ↔ Realized144 := by
  constructor
  · intro bad
    obtain ⟨i,hi,w⟩ := counterexample_iff_general93.mp bad
    rcases hi with rfl | rfl | rfl | rfl
    · obtain ⟨Ω,B,p,ψ,u,dom,eq,qs,m,r,h,sec,rows,per,d,pole,obs⟩ := witnessCubic0g w
      have sel : Selected80 h 0 := .inl ⟨rfl,le_of_eq d⟩
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,.inl ⟨sel,per,d,pole,obs⟩⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,tk,tw,c⟩ := witness_independentW1f w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,.inr (.inl ⟨sel,tk,tw,c,poleW1g h r rows tw c⟩)⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,s⟩ := witness_response2g w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,.inr (.inr (.inl ⟨sel,s⟩))⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,rest⟩ := witness_fourW4a w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,.inr (.inr (.inr rest))⟩
  · rintro ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,_⟩ claim
    have out := claim Ω B p dom eq ⟨ψ,u,qs⟩
    exact (nonround_iff_ready dom eq qs).mpr ⟨m,h⟩ ((output_iff_round dom eq qs).mp out)

theorem conjectureA_iff_no_cases144 : QSR.Target.ConjectureA ↔ ¬ Realized144 := by
  rw [← counterexample_iff_cases144,not_not]

end QSR.Integration


