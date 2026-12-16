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

theorem checkZ : zeroCheck ((((trim (phase5.code.mul phase4.rate.code)).plus force.code).plus (trim (phase4.code.mul phase4.code)).neg).plus (trim ((trim ((PackT.Data.lit 2).mul phase0.code)).mul phase10.code)).neg)=true := by decide +kernel
theorem moveZ (f : Frame O s (point p s)) :
    Small O s ((((phase5.atK p s*phase4.rate.atK p s)+force.atK p s)-(phase4.atK p s*phase4.atK p s))-((2*phase0.atK p s)*phase10.atK p s)) := by
  have a := (((((phase5.valid f).mul (phase4.rate.valid f)).plus (force.valid f)).plus ((phase4.valid f).mul (phase4.valid f)).neg).plus (((Valid.lit f 2).mul (phase0.valid f)).mul (phase10.valid f)).neg).zero checkZ
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastGg
