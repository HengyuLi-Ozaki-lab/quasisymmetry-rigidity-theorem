import Integral2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 170000
attribute [local instance] czW1f

variable {Ω : Set V} {B₁ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₁ Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η M x y v d : K}
structure Dynamics2l (h : Ready u m) (O : ValuationSubring K)
    (η R p t w A J X Y B Dx Dy DDy W1 : K) (p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ : ResidueField O) : Prop where
  co : ConstantsIn O
  g : Tangent69 h O η
  dp : Tick2k h η p (-p*(p+2)+X)
  dt : Tick2k h η t ((2-p)*t)
  dw : Tick2k h η w (η*W1)
  dA : Tick2k h η A (2*(p-2)*A)
  dJ : Tick2k h η J 0
  dX : Tick2k h η X Dx
  dY : Tick2k h η Y Dy
  dB : Tick2k h η B (-4*X-4*(p+2)*Y-p*B-B*Y)
  dE : Tick2k h η η (-p*η)
  db : Tick2k h η Dy DDy
  rp : Reduces O p p₀
  rt : Reduces O t t₀
  rw : Reduces O w w₀
  rA : Reduces O A A₀
  rJ : Reduces O J J₀
  rX : Reduces O (R*X) X₀
  rY : Reduces O (R*Y) Y₀
  rB : Reduces O (R*B) B₀
  rE : Reduces O (R*η) 1
  iw : W1∈O
  fp : Pair74 h O η 1 p₀ (-p₀*(p₀+2))
  good : Correct2k h O η R p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ 1

end QSR.Integration.Ord.AxisField.Lower
