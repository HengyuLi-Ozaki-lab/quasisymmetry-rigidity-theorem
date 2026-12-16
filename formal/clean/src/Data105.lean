import Assembly104
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000


/-- Data at the zero-g rotation. The scale σ is chosen from T+1 and G. -/
structure Seed105 (O : ValuationSubring K) (ρ E T V G σ : K) (z g : ResidueField O) : Prop where
  ne : E ≠ 0
  ng : G ≠ 0
  rt : Reduces O T (-1)
  rv : Reduces O V 1
  rg : Reduces O G 0
  sz : Reduces O ((T+1)/σ) z
  sg : Reduces O (G/σ) g
  rm : Reduces O ((2*(V+T+G)+G*T+2*T*(T+1))/G) 1
  re : Reduces O (E/G) 0
  rate : ρ*δ E = (1-(V-1))*E
  sol : Solved102 O ρ E T V G (-1) 1 0

/-- First-order consequences used in the normalized product calculation. -/
structure Base105 (O : ValuationSubring K) (ρ E T V G σ : K) (z g : ResidueField O) : Prop where
  sp : Reduces O ((V-1)/σ) 0
  sq : Reduces O (G*(V-1)/E) 1
  se : Reduces O ((E/G)/σ) 0
  ee : Reduces O (E/σ) 0
  sb : Reduces O ((V+T+G)/σ) (z+g)
  sm : Reduces O ((2*(V+T+G)+G*T+2*T*(T+1))/σ) g
  dt : Reduces O (ρ*δ T/σ) (-g)
  dg : Reduces O (ρ*δ G/σ) g

end QSR.Integration.Ord.AxisField.Lower

