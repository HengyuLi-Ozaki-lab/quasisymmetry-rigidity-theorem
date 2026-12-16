import Assembly108
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

/-- In this file e denotes half of red(E/σ). -/
structure Seed110 (O : ValuationSubring K) (ρ E T V U F L G σ : K)
    (e t g : ResidueField O) : Prop where
  ne : E ≠ 0
  re : Reduces O E 0
  rt : Reduces O T 0
  rv : Reduces O V 0
  rg : Reduces O G 0
  se : Reduces O (E/σ) (2*e)
  st : Reduces O (T/σ) t
  sg : Reduces O (G/σ) g
  p : Reduces O ((V+2*T+U+G)/E) 1
  h : Reduces O ((F-L+V*T-U+G*V)/E) (-1)
  f : Reduces O ((T*F+2*V*U+L)/E) 0
  sol : Solved102 O ρ E T V G 0 0 0
  rate : ρ*δ E=(1-(V-1))*E

structure Jets110 (O : ValuationSubring K) (ρ E T V U F L G σ : K)
    (e t g : ResidueField O) : Prop where
  m : Reduces O ((2*(V+T+G)+G*T+2*T*(T+1))/E) 1
  u : Reduces O U 0
  sv : Reduces O (V/σ) (e-2*t-g)
  su : Reduces O (U/σ) e
  sf : Reduces O (F/σ) (-e)
  sl : Reduces O (L/σ) 0
  dt : Reduces O (ρ*δ T/σ) (t+e)
  dg : Reduces O (ρ*δ G/σ) g
  de : Reduces O (ρ*δ E/σ) (4*e)

structure Center110 (O : ValuationSubring K) (ρ E T V U F L G N σ : K)
    (e t g : ResidueField O) : Prop where
  rn : Reduces O N 1
  dn : Reduces O ((ρ*δ N+N-1)/σ) 0
  p : Reduces O (((V+2*T+U+G)/E-N)/σ) t
  h : Reduces O (((F-L+V*T-U+G*V)/E+1)/σ) (3*t+4*g)
  f : Reduces O (((T*F+2*V*U+L)/E)/σ) (4*(e-2*t-g)+2*e)


end QSR.Integration.Ord.AxisField.Lower

