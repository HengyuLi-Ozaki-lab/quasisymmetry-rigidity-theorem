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

theorem checkX0 : zeroCheck (phase6.code.plus (trim (phase5.code.mul phase5.rate.code)))=true := by decide +kernel
theorem moveX0 (f : Frame O s (point p s)) :
    Small O s (phase6.atK p s+(phase5.atK p s*phase5.rate.atK p s)) := by
  have a := ((phase6.valid f).plus ((phase5.valid f).mul (phase5.rate.valid f))).zero checkX0
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkX1 : zeroCheck (phase7.code.plus (trim (phase5.code.mul phase6.rate.code)))=true := by decide +kernel
theorem moveX1 (f : Frame O s (point p s)) :
    Small O s (phase7.atK p s+(phase5.atK p s*phase6.rate.atK p s)) := by
  have a := ((phase7.valid f).plus ((phase5.valid f).mul (phase6.rate.valid f))).zero checkX1
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkX2 : zeroCheck (phase8.code.plus (trim (phase5.code.mul phase7.rate.code)))=true := by decide +kernel
theorem moveX2 (f : Frame O s (point p s)) :
    Small O s (phase8.atK p s+(phase5.atK p s*phase7.rate.atK p s)) := by
  have a := ((phase8.valid f).plus ((phase5.valid f).mul (phase7.rate.valid f))).zero checkX2
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkX3 : zeroCheck (phase9.code.plus (trim (phase5.code.mul phase8.rate.code)))=true := by decide +kernel
theorem moveX3 (f : Frame O s (point p s)) :
    Small O s (phase9.atK p s+(phase5.atK p s*phase8.rate.atK p s)) := by
  have a := ((phase9.valid f).plus ((phase5.valid f).mul (phase8.rate.valid f))).zero checkX3
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastGg
