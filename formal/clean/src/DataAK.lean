import AssembleAK
import ProfileAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}


structure Data (h : Ready u m) (O : ValuationSubring K) (η r z x y T W L j : K)
    (n t w l j₀ i : ResidueField O) : Prop where
  rr : Reduces O r 0
  ra : Reduces O ((x-px z r)/η) (ax n t w l j₀)
  rb : Reduces O ((y-py z r)/η) (ay n t w l j₀)
  mz : z∈intrinsic h
  mr : r∈intrinsic h
  mx : x∈intrinsic h
  my : y∈intrinsic h
  mt : T∈intrinsic h
  mw : W∈intrinsic h
  ml : L∈intrinsic h
  mj : j∈intrinsic h
  hx : Wave O r (x-2) (-2) (-2) (-6*n)
  hy : Wave O r y 0 0 (-12*n)
  sz : Wave O r (η*δ z) (z*(2-z)) (n*(2-n)) (-2*n^2)
  sr : Reduces O ((η*δ r)/r) n
  rz : Reduces O z n
  rt : Reduces O T t
  rw : Reduces O W w
  rl : Reduces O L l
  rj : Reduces O j j₀
  dw : δ W∈O
  de : δ η= -(x-2)
  dx : η*δ x=y
  dt : η*δ T=(2-(x-2))*T
  dl : η*δ L=2*((x-2)-2)*L
  dj : δ j=0
  dd : η*δ (4*z^2*r)=(2-z)*(4*z^2*r+4*z)-4*(η*δ z)
  wm : Wave O r (eqM2g (x-2) z (4*z^2*r+4*z) (η*δ z)/η) (mu z T W L) (mu n t w l) (MixedAK.mx n t w l)
  wh : Wave O r (rawH (x-2) z (4*z^2*r+4*z) y (η*δ y) (η*δ z) (η*δ (η*δ z))/η)
    (h0 z T W L) (h0 n t w l) (h1 n t w l)
  wg : Wave O r (rawG (x-2) z (4*z^2*r+4*z) y (η*δ y) (η*δ z) (η*δ (η*δ z))/η)
    (b0 z T W L j) (b0 n t w l j₀) (b1 n t w l j₀ i)
  dn : Pair74 h O η 1 n (n*(2-n))
  tdot : Pair74 h O η 1 t (4*t)
  wdot : Pair74 h O η 1 w 0
  ldot : Pair74 h O η 1 l (-8*l)
  jdot : Pair74 h O η 1 j₀ 0
  idot : Pair74 h O η 1 i 0

end QSR.Integration.Ord.AxisField.Lower.MixedAK
