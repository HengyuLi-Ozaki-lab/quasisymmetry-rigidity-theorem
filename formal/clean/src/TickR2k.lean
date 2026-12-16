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
theorem tickR2k :
    Tick2k h η (obs2k p t w A J X Y B η) ((rOne2k p t w A J X Y B η)+(-3*p/2 - 15/2)*(64*(Dx-dx2k p t w A X Y B η))+(3*p^2/2 - 21*p + 6)*(rowP2k p t w A J X Y B η Dx Dy DDy)+(-2304*A*η*X*p^2 + 1152*A*η*X*p + 4608*A*η*X + 144*B*X - 144*B*Y*p + 144*B*Y + 120*η^2*W1*p^3 + 120*η^2*W1*p^2 + 1920*η^2*W1*p + 144*η*J*X*p^2 - 192*η*J*X*p - 384*η*J*X + 360*η*X*p^2*w + 36*η*X*p*t + 240*η*X*p*w - 108*η*X*t + 1920*η*X*w - 96*X^2 + 96*X*Y*p - 672*X*Y)) := by
  have u := (((((((c.dp.times c.dp).times (c.dp.times (c.dw.times c.dE))).num 120).plus (((c.dp.times c.dp).times (c.dp.times (c.dA.times c.dE))).num 768).neg).plus ((((c.dp.times c.dp).times (c.dp.times (c.dJ.times c.dE))).num 48).plus ((((c.dp.times c.dp).times (c.dt.times c.dE)).num 18).plus (((c.dp.times c.dp).times (c.dw.times c.dE)).num 120)))).plus (((((c.dp.times c.dp).times (c.dA.times c.dE)).num 576).plus (((c.dp.times c.dp).times (c.dJ.times c.dE)).num 96).neg).plus (((c.dp.times (c.dp.times c.dY)).num 48).plus (((c.dp.times (c.dt.times c.dE)).num 108).neg.plus ((c.dp.times (c.dw.times c.dE)).num 1920))))).plus (((((c.dp.times (c.dA.times c.dE)).num 4608).plus ((c.dp.times (c.dJ.times c.dE)).num 384).neg).plus (((c.dp.times c.dX).num 96).neg.plus (((c.dp.times c.dY).num 672).neg.plus ((c.dp.times c.dB).num 144)))).plus ((((c.dt.times c.dE).num 288).neg.plus ((c.dA.times c.dE).num 768)).plus ((c.dX.num 480).neg.plus ((c.dY.num 192).plus (c.dB.num 144).neg)))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at u
  unfold obs2k rOne2k rowP2k dx2k
  convert u using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
