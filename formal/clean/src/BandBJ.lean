import JetBJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB

structure Band (O : ValuationSubring K) (σ : ℕ → K) (ρ θ : K) : Prop where
  nr : ρ≠0
  sr : Reduces O ρ 0
  nt : θ≠0
  st : Reduces O θ 0
  base : σ 10=ρ
  a : σ 9/ρ^2/θ∈O
  z : σ 12/ρ^2/θ∈O
  u : (2*coreBB σ-ρ)/ρ/θ∈O
  y : (σ 11+ρ^2)/ρ^2/θ∈O
  max : θ=σ 9/ρ^2 ∨ θ=σ 12/ρ^2 ∨ θ=(2*coreBB σ-ρ)/ρ ∨ θ=(σ 11+ρ^2)/ρ^2

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
