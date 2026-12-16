import Impossible2k
import LiftP2k
import LiftH2k
import LiftG2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 170000
attribute [local instance] czW1f

variable {Ω : Set V} {B₁ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₁ Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R p t w A J X Y B Dx Dy DDy W1 : K}
variable {p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ : ResidueField O}
variable (c : Dynamics2k h O η R p t w A J X Y B Dx Dy DDy W1 p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀)

include c in
theorem finish2k (np : p₀≠ -2) (ne : B₀-4*Y₀≠0)
    (hP : Reduces O (R*rowP2k p t w A J (R*X) (R*Y) (R*B) (R*η) (R*Dx) (R*Dy) (R*DDy))
       (-quadP2k p₀ 0 X₀ Y₀ B₀ (dx2k p₀ t₀ w₀ A₀ X₀ Y₀ B₀ 0) (dy2k p₀ t₀ w₀ A₀ X₀ Y₀ B₀ 0)))
    (hH : Reduces O (R*rowH2k p t w A J (R*X) (R*Y) (R*B) (R*η) (R*Dx) (R*Dy) (R*DDy))
       (-quadH2k p₀ 0 X₀ Y₀ B₀ (dx2k p₀ t₀ w₀ A₀ X₀ Y₀ B₀ 0) (dy2k p₀ t₀ w₀ A₀ X₀ Y₀ B₀ 0)))
    (hG : Reduces O (R*rowG2k p t w A J (R*X) (R*Y) (R*B) (R*η) (R*Dx) (R*Dy) (R*DDy))
       (-quadG2k p₀ 0 X₀ Y₀ B₀ (dx2k p₀ t₀ w₀ A₀ X₀ Y₀ B₀ 0) (dy2k p₀ t₀ w₀ A₀ X₀ Y₀ B₀ 0))) : False := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  apply impossible2k c np ne
  · unfold rowP2k
    unfold rowP2k quadP2k at hP
    try unfold dx2k dy2k at hP
    try unfold dy2k at hP
    convert hP using 1 <;> ring
  · unfold rowH2k
    unfold rowH2k quadH2k at hH
    try unfold dx2k dy2k at hH
    try unfold dy2k at hH
    convert hH using 1 <;> ring
  · unfold rowG2k
    unfold rowG2k quadG2k at hG
    try unfold dx2k dy2k at hG
    try unfold dy2k at hG
    convert hG using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
