import Tick2k
import Linear2k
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
theorem tickX2k :
    Tick2k h η (rowP2k p t w A J X Y B η Dx Dy DDy) ((rowH2k p t w A J X Y B η Dx Dy DDy)+(1)*(64*(Dx-dx2k p t w A X Y B η))+(-p - 6)*(rowP2k p t w A J X Y B η Dx Dy DDy)+(96*A*η*X*p^2 - 512*A*η*X*p - 384*A*η*X - 8*B*X + 8*B*Y*p - 80*η^2*W1*p - 80*η*X*w + 96*X*Y)) := by
  have u := ((((((c.dp.times c.dp).times (c.dp.times (c.dA.times c.dE))).num 32).plus (((c.dp.times c.dp).times (c.dA.times c.dE)).num 256).neg).plus (((c.dp.times (c.dw.times c.dE)).num 80).neg.plus (((c.dp.times (c.dA.times c.dE)).num 384).neg.plus ((c.dp.times c.dY).num 96)))).plus ((((c.dp.times c.dB).num 8).neg.plus (((c.dt.times c.dE).num 16).plus ((c.dA.times c.dE).num 512))).plus ((c.dX.num 32).plus ((c.dY.num 64).plus (c.db.num 32)))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at u
  unfold rowP2k rowH2k dx2k
  convert u using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
