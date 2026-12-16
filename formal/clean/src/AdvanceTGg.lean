import PathGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGg
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 870000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

namespace Taylor
variable {s : K} {p : Params}

theorem checkT0 : zeroCheck (phase11.code.plus (trim (phase5.code.mul (phase10.rate.code.plus phase10.code.neg))))=true := by decide +kernel
theorem moveT0 (f : Frame O s (point p s)) :
    Small O s (phase11.atK p s+(phase5.atK p s*(phase10.rate.atK p s-phase10.atK p s))) := by
  have a := ((phase11.valid f).plus ((phase5.valid f).mul ((phase10.rate.valid f).plus (phase10.valid f).neg))).zero checkT0
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkT1 : zeroCheck (phase12.code.plus (trim (phase5.code.mul (phase11.rate.code.plus phase11.code.neg))))=true := by decide +kernel
theorem moveT1 (f : Frame O s (point p s)) :
    Small O s (phase12.atK p s+(phase5.atK p s*(phase11.rate.atK p s-phase11.atK p s))) := by
  have a := ((phase12.valid f).plus ((phase5.valid f).mul ((phase11.rate.valid f).plus (phase11.valid f).neg))).zero checkT1
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkT2 : zeroCheck (phase13.code.plus (trim (phase5.code.mul (phase12.rate.code.plus phase12.code.neg))))=true := by decide +kernel
theorem moveT2 (f : Frame O s (point p s)) :
    Small O s (phase13.atK p s+(phase5.atK p s*(phase12.rate.atK p s-phase12.atK p s))) := by
  have a := ((phase13.valid f).plus ((phase5.valid f).mul ((phase12.rate.valid f).plus (phase12.valid f).neg))).zero checkT2
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkT3 : zeroCheck (phase14.code.plus (trim (phase5.code.mul (phase13.rate.code.plus phase13.code.neg))))=true := by decide +kernel
theorem moveT3 (f : Frame O s (point p s)) :
    Small O s (phase14.atK p s+(phase5.atK p s*(phase13.rate.atK p s-phase13.atK p s))) := by
  have a := ((phase14.valid f).plus ((phase5.valid f).mul ((phase13.rate.valid f).plus (phase13.valid f).neg))).zero checkT3
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastGg
