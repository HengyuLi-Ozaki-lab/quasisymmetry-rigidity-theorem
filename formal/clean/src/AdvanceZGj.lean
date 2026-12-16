import FaultGj
import BucketGj

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3700000000
set_option maxRecDepth 260000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open FastGg.Taylor TenJet
variable {s : K} {p : Params}

theorem checkZ : zeroCheck (((((trim 5 (Bucket.product 5 (trim 5 (Bucket.product 5 ((PackT.Data.lit 2)).neg phase5.code)) phase4.rate.code)).plus force.code.neg).plus (trim 5 (Bucket.product 5 phase4.code phase4.code))).plus (trim 5 (Bucket.product 5 (trim 5 (Bucket.product 5 (PackT.Data.lit 2) phase0.code)) phase10.code))).plus (fault2.mono 2).code.neg)=true := by decide +kernel
theorem moveZ (f : Frame O s (point p s)) :
    Small O s 5 (((((((-2)*phase5.atK p s)*phase4.rate.atK p s)-force.atK p s)+(phase4.atK p s*phase4.atK p s))+((2*phase0.atK p s)*phase10.atK p s))-(fault2.mono 2).atK p s) := by
  have a := (((((Bucket.mul (Bucket.mul ((Valid.lit (n:=5) f 2)).neg (curve phase5 5 f)) (curve phase4.rate 5 f)).plus (curve force 5 f).neg).plus (Bucket.mul (curve phase4 5 f) (curve phase4 5 f))).plus (Bucket.mul (Bucket.mul (Valid.lit (n:=5) f 2) (curve phase0 5 f)) (curve phase10 5 f))).plus (curve (fault2.mono 2) 5 f).neg).zero checkZ
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

end QSR.Integration.Ord.AxisField.Lower.FastGj
