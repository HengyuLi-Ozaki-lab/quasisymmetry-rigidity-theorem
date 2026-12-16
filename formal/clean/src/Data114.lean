import Assembly113
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

/-- A small coefficient whose normalized rate is prescribed modulo o(E/G). -/
structure Mode114 (O : ValuationSubring K) (ρ E G k z : K) : Prop where
  mem : z ∈ intrinsic h
  red : Reduces O z 0
  rate : Reduces O ((ρ*δ z+k*z)*G/E) 0

/-- A contribution to a row smaller than G, with prescribed rate modulo o(E). -/
structure Shift114 (O : ValuationSubring K) (ρ E G k z : K) : Prop where
  mem : z ∈ intrinsic h
  red : Reduces O (z/G) 0
  rate : Reduces O ((ρ*δ z+k*z)/E) 0

/-- Transfer at the top three normalized rows, retaining the corrections. -/
def Top114 (O : ValuationSubring K) (ρ E G Z D a I P H F : K) : Prop :=
  ∃ p₀ p₁ h₀, Shift114 h O ρ E G 0 p₀ ∧ Shift114 h O ρ E G 1 p₁ ∧
    Shift114 h O ρ E G 0 h₀ ∧ Reduces O ((2*a*(ρ^1*P/D/Z)-(p₀+p₁))/E) 0 ∧
    Reduces O ((-2*I*a*(ρ^2*H/D/Z)-h₀)/E) 3 ∧ Reduces O (2*a*(ρ^3*F/D/Z)/E) 1

end QSR.Integration.Ord.AxisField.Lower

