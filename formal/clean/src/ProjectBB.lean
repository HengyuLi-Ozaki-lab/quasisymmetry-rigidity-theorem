import StepBBB
import StepCBB
import StepFBB
import StepDBB
import StepEBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K}
variable {σ : ℕ → K}


theorem project8 (c : Stage O R σ) (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (b : OctBounds O R σ) : OctSolution O R σ := by
  obtain ⟨cm,cy,cq⟩ := solve8 c l g b
  have cb := step8B c l g b cm cy cq
  have cc := step8C c l g b cm cy cb
  have cf := step8F c l g cm cy cb cc
  have cd := step8D c l g cm cy cf
  have ce := step8E c l g cm cy cd
  exact ⟨cm,cy,cq,cb,cc,cf,cd,ce⟩


end QSR.Integration.Ord.AxisField.Lower.OriginAS
