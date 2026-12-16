import GradeTC
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTC
open FaceZ





structure Env (O : ValuationSubring K) (η z : K) (Z : ResidueField O) where
  zn : Zone O η z Z
  a : K
  a₀ : ResidueField O
  gra : Gr O η z (0) (0) a a₀
  c : K
  c₀ : ResidueField O
  grc : Gr O η z (0) (0) c c₀
  l : K
  l₀ : ResidueField O
  grl : Gr O η z (0) (0) l l₀
  w : K
  w₀ : ResidueField O
  grw : Gr O η z (1) (0) w w₀
  p5 : K
  p5₀ : ResidueField O
  grp5 : Gr O η z (0) (0) p5 p5₀
  p6 : K
  p6₀ : ResidueField O
  grp6 : Gr O η z (0) (0) p6 p6₀
  p7 : K
  p7₀ : ResidueField O
  grp7 : Gr O η z (0) (0) p7 p7₀
  p8 : K
  p8₀ : ResidueField O
  grp8 : Gr O η z (0) (0) p8 p8₀
  p9 : K
  p9₀ : ResidueField O
  grp9 : Gr O η z (0) (0) p9 p9₀
  p10 : K
  p10₀ : ResidueField O
  grp10 : Gr O η z (0) (0) p10 p10₀
  p11 : K
  p11₀ : ResidueField O
  grp11 : Gr O η z (0) (0) p11 p11₀
  p12 : K
  p12₀ : ResidueField O
  grp12 : Gr O η z (0) (0) p12 p12₀
  p13 : K
  p13₀ : ResidueField O
  grp13 : Gr O η z (0) (0) p13 p13₀
  p14 : K
  p14₀ : ResidueField O
  grp14 : Gr O η z (0) (0) p14 p14₀
  p15 : K
  p15₀ : ResidueField O
  grp15 : Gr O η z (0) (0) p15 p15₀
  p16 : K
  p16₀ : ResidueField O
  grp16 : Gr O η z (0) (0) p16 p16₀
  k : K
  k₀ : ResidueField O
  grk : Gr O η z (1) (1) k k₀
  t : K
  t₀ : ResidueField O
  grt : Gr O η z (-1) (-1) t t₀
  x : K
  x₀ : ResidueField O
  grx : Gr O η z (1) (0) x x₀
  d : K
  d₀ : ResidueField O
  grd : Gr O η z (2) (0) d d₀
  f : K
  f₀ : ResidueField O
  grf : Gr O η z (3) (0) f f₀
  g : K
  g₀ : ResidueField O
  grg : Gr O η z (4) (0) g g₀
  v : K
  v₀ : ResidueField O
  grv : Gr O η z (1) (1) v v₀
  p : K
  p₀ : ResidueField O
  grp : Gr O η z (2) (1) p p₀
  q : K
  q₀ : ResidueField O
  grq : Gr O η z (3) (1) q q₀
  r : K
  r₀ : ResidueField O
  grr : Gr O η z (4) (1) r r₀

end CommonTC
end QSR.Integration.Ord.AxisField.Lower
