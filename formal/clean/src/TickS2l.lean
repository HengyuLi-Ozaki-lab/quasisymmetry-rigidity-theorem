import Context2l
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
variable (c : Dynamics2l h O η R p t w A J X Y B Dx Dy DDy W1 p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀)

include c in
theorem tickS2l :
    Tick2k h η (rOne2k p t w A J X Y B η) ((rTwo2k p t w A J X Y B η)+(21*p^2/4 + 30*p + 21)*(64*(Dx-dx2k p t w A X Y B η))+(-15*p^3/2 + 51*p^2 + 6*p - 36)*(rowP2k p t w A J X Y B η Dx Dy DDy)+(-240*A*η*X*p^4 + 9600*A*η*X*p^3 + 2304*A*η*X*p^2 - 26112*A*η*X*p - 8448*A*η*X + 36*B*X*p^2 - 816*B*X*p + 240*B*X - 12*B*Y*p^3 + 408*B*Y*p^2 - 240*B*Y*p - 480*B*Y - 480*η^2*W1*p^4 - 1200*η^2*W1*p^3 - 7680*η^2*W1*p^2 - 5760*η^2*W1*p - 768*η*J*X*p^3 + 2304*η*J*X*p + 768*η*J*X - 1920*η*X*p^3*w - 216*η*X*p^2*t - 3600*η*X*p^2*w + 528*η*X*p*t - 15360*η*X*p*w + 1200*η*X*t - 5760*η*X*w + 672*X^2*p + 1920*X^2 - 720*X*Y*p^2 + 3264*X*Y*p + 192*X*Y)) := by
  have u := (((((((c.dp.times (c.dp.times c.dp)).times ((c.dp.times c.dp).times (c.dA.times c.dE))).num 48).neg.plus ((((c.dp.times (c.dp.times c.dp)).times (c.dp.times (c.dw.times c.dE))).num 480).neg.plus (((c.dp.times (c.dp.times c.dp)).times (c.dp.times (c.dA.times c.dE))).num 2400))).plus (((((c.dp.times (c.dp.times c.dp)).times (c.dp.times (c.dJ.times c.dE))).num 192).neg.plus (((c.dp.times c.dp).times (c.dp.times (c.dt.times c.dE))).num 72).neg).plus ((((c.dp.times c.dp).times (c.dp.times (c.dw.times c.dE))).num 1200).neg.plus (((c.dp.times c.dp).times (c.dp.times (c.dA.times c.dE))).num 768)))).plus (((((c.dp.times c.dp).times (c.dp.times c.dY)).num 240).neg.plus ((((c.dp.times c.dp).times (c.dp.times c.dB)).num 12).plus (((c.dp.times c.dp).times (c.dt.times c.dE)).num 264))).plus (((((c.dp.times c.dp).times (c.dw.times c.dE)).num 7680).neg.plus (((c.dp.times c.dp).times (c.dA.times c.dE)).num 13056).neg).plus ((((c.dp.times c.dp).times (c.dJ.times c.dE)).num 1152).plus ((c.dp.times (c.dp.times c.dX)).num 336))))).plus (((((c.dp.times (c.dp.times c.dY)).num 1632).plus (((c.dp.times (c.dp.times c.dB)).num 408).neg.plus ((c.dp.times (c.dt.times c.dE)).num 1200))).plus ((((c.dp.times (c.dw.times c.dE)).num 5760).neg.plus ((c.dp.times (c.dA.times c.dE)).num 8448).neg).plus (((c.dp.times (c.dJ.times c.dE)).num 768).plus ((c.dp.times c.dX).num 1920)))).plus ((((c.dp.times c.dY).num 192).plus (((c.dp.times c.dB).num 240).plus ((c.dt.times c.dE).num 768))).plus ((((c.dA.times c.dE).num 1536).plus (c.dX.num 1344)).plus ((c.dY.num 1152).neg.plus (c.dB.num 480))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at u
  unfold rOne2k rTwo2k rowP2k dx2k
  convert u using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
