import Assembly64
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

structure Taylor65 {F : Type} [Field F] (O : ValuationSubring F) (t x c d : F) : Prop where
  base : c ∈ O
  term : ∃ u : F, u ∈ O ∧ x = c + t*u ∧ Reduces O (u-d) 0


end QSR.Integration.Ord.AxisField.Fast
