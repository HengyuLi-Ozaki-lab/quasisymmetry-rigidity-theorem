import StepBBG
import StepCBG
import StepFBG
import StepDBG
import StepEBG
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
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R : K}
variable {σ : ℕ → K}

structure Full10 (O : ValuationSubring K) (ρ : K) (σ : ℕ → K) : Prop where
  b : Tiny134 O ((ρ^2)^5) (tenB.eval σ)
  c : Tiny134 O ((ρ^2)^5) (tenC.eval σ)
  f : Tiny134 O ((ρ^2)^5) (tenF.eval σ)
  e : Tiny134 O ((ρ^2)^5) (tenE.eval σ)

theorem SourceBG.project (a : SourceBG h O η ρ σ) : Full10 O ρ σ := by
  have q := a.solve
  have b := a.stepB q
  have c := a.stepC q b
  have f := a.stepF q b c
  have d := a.stepD q f
  exact ⟨b,c,f,a.stepE q d⟩

end QSR.Integration.Ord.AxisField.Lower.OriginAS
