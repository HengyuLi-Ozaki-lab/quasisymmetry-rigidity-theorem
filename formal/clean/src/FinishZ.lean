import FinishY
import ScreenZ
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000

open QSR.Integration.Ord.AxisField.Lower.FaceZ

theorem tangentZ (w : Witness80 1) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 1 ∧ Transcendental ℂ (W h) ∧
      CurvatureTwo h ∧ EndsW1o h ∧
      (∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (Third.k h)⁻¹ 0 → Scales h r O) ∧
      ∃ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) ∧ Reduces O (Third.k h)⁻¹ 0 ∧ Scales h r O := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,tw,cur,prev,tng,O,base,st,a⟩ := tangentY w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,tw,cur,prev,
    fun A b c => scales r rows tw prev b c (tng A b c),
    O,base,st,scales r rows tw prev base st a⟩

end QSR.Integration
