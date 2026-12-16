import Assembly64
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

noncomputable def higher66 (i : ℕ) : ℕ := if 3 ≤ order56 6 i then 1 else 0

noncomputable def weight66 (m : ℕ) : ℕ := cost63 (order56 6) m 36
noncomputable def level66 (m : ℕ) : ℕ := cost63 (level56 6) m 36
noncomputable def count66 (m : ℕ) : ℕ := cost63 higher66 m 36
noncomputable def depth66 (b m : ℕ) : ℕ := b - level66 m + count66 m

def Scaled66 {F : Type} [Field F] (O : ValuationSubring F) (ε e s : F)
    (σ : ℕ → F) (ρ : ℕ → ResidueField O) : Prop :=
  ∀ i : ℕ, i < 36 → order56 6 i < 99 →
    Reduces O ((ε^order56 6 i * e^level56 6 i * σ i) / s^higher66 i) (ρ i)

end QSR.Integration.Ord.AxisField.Fast
