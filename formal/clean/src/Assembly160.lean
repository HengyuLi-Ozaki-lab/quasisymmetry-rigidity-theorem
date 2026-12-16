import Ends160
import Witness160

noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 170000

variable {Ω : Set V} {B u : Target.Field} {ψ : Scalar} {m : Mark Ω B ψ}

def Cases160 (h : Ready u m) (r : Remaining) : Prop :=
  CaseZero160 h r ∨ CaseOne160 h r ∨ (Selected80 h 2 ∧ Response160 h r)

theorem recover159 {h : Ready u m} {r : Remaining} (cases : Cases160 h r) :
    Cases159 h r := by
  rcases cases with z | o | ⟨sel,t⟩
  · exact .inl (old_zero160 z)
  · exact .inr (.inl (old_one160 o))
  exact .inr (.inr ⟨sel,narrow160 h r t⟩)

def Realized160 : Prop :=
  ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
      m.Sections u p r ∧ FieldRows h r ∧ FourN.readW0n h r rawF2W0n = 0 ∧ Cases160 h r

theorem counterexample_iff_cases160 : (¬ QSR.Target.ConjectureA) ↔ Realized160 := by
  constructor
  · intro bad
    obtain ⟨i,hi,w⟩ := counterexample_iff_general158.mp bad
    rcases hi with rfl | rfl | rfl
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,z⟩ := witness_fiber0t w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inl z⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,o⟩ := tangentAB w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inr (.inl o)⟩
    · obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,t⟩ := witness_narrow2w w
      exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,vanishF2W0n h r rows,.inr (.inr ⟨sel,response160 h r rows t⟩)⟩
  rintro ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,zero,cases⟩
  exact counterexample_iff_cases159.mpr ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,zero,
    recover159 cases⟩

theorem conjectureA_iff_no_cases160 : QSR.Target.ConjectureA ↔ ¬ Realized160 := by
  rw [← counterexample_iff_cases160,not_not]

end QSR.Integration
