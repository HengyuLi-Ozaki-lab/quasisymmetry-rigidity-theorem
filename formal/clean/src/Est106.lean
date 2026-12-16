import Base105
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

/-- Residues and leading variations used for the three normalized
equations. The upper-case symbols denote actual elements, not residues. -/
structure Est106 (O : ValuationSubring K) (σ T V U F L c n Y : K) (z g : ResidueField O) : Prop where
  t : Reduces O T (-1)
  v : Reduces O V 1
  u : Reduces O U 1
  st : Reduces O ((T+1)/σ) z
  sv : Reduces O ((V-1)/σ) 0
  su : Reduces O ((U-1)/σ) (-2*z-g)
  sf : Reduces O ((F-1)/σ) 0
  sl : Reduces O ((L+1)/σ) (3*z+2*g)
  rc : Reduces O c 0
  rn : Reduces O n 0
  sy : Reduces O (Y/σ) 0
  ry : Reduces O Y 0

end QSR.Integration.Ord.AxisField.Lower

