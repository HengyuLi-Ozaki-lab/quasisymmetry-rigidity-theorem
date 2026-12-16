import Assembly134
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000

structure Side135 (O : ValuationSubring K) (σ : ℕ → K) (t y z s : K) : Prop where
  mem : ∀ j, j < 12 ∨ 17 < j → σ j ∈ O
  jets : ∀ j, 14 ≤ j → j ≤ 17 → y * σ j ∈ O
  sq : σ 0 ^ 2 = -1
  nt : t ≠ 0
  ny : y ≠ 0
  gt : σ 1 = t*y
  xy : y*σ 12 = 1
  zy : y^2*σ 13 = z
  st : Reduces O t 0
  sy : Reduces O y 0
  sz : Reduces O z 0
  sa : Reduces O (σ 9) 0
  sj : Reduces O (σ 1 * σ 9 * σ 13) 0
  iy : y/s ∈ O
  iz : z/s ∈ O

end QSR.Integration.Ord.AxisField.Lower
