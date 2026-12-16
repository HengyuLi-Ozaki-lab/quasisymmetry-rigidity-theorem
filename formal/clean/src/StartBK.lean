import PowerBE
import AttachBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000

namespace ExactBH
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

structure Incoming (h : Ready u m) (O : ValuationSubring K) (η : K) (σ : ℕ → K) : Prop where
  st : Stage O ((σ 10)^2) σ
  mv : DeepMotion h O η σ
  nr : σ 10 ≠ 0
  nu : σ 13 ≠ 0
  hw : ∃ w, Reduces O (σ 1) w ∧ w ≠ 0
  ra : Reduces O (σ 9*σ 14/(σ 10)^2) (1/4)
  ip : let ρ := σ 10
       let T := σ 14
       let A := σ 9*T/ρ^2
       (σ 0*σ 2*T*σ 13/ρ-(1-4*A)/2-4*ρ*A)/ρ^2∈O
  iz : let ρ := σ 10
       let T := σ 14
       let A := σ 9*T/ρ^2
       (σ 12/ρ^2-2*A+4*ρ*A^2+10*ρ*A*(1-4*A)*σ 1/T)/ρ^2∈O
  iy : let ρ := σ 10
       let A := σ 9*σ 14/ρ^2
       (σ 11/ρ^2+1+8*A-32*ρ*A^2)/ρ^2∈O
  raw : ∀ θ : K, θ≠0 → (σ 13/σ 10)/θ∈O → ZeroBE.Inputs O σ (θ*σ 10^9)

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
