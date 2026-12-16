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

theorem checkT0 : zeroCheck (phase11.code.plus (trim 5 (Bucket.product 5 (trim 5 (Bucket.product 5 (PackT.Data.lit 2) phase5.code)) phase10.rate.code)))=true := by decide +kernel
theorem moveT0 (f : Frame O s (point p s)) :
    Small O s 5 (phase11.atK p s+((2*phase5.atK p s)*phase10.rate.atK p s)) := by
  have a := ((curve phase11 5 f).plus (Bucket.mul (Bucket.mul (Valid.lit (n:=5) f 2) (curve phase5 5 f)) (curve phase10.rate 5 f))).zero checkT0
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkT1 : zeroCheck (phase12.code.plus (trim 5 (Bucket.product 5 (trim 5 (Bucket.product 5 (PackT.Data.lit 2) phase5.code)) phase11.rate.code)))=true := by decide +kernel
theorem moveT1 (f : Frame O s (point p s)) :
    Small O s 5 (phase12.atK p s+((2*phase5.atK p s)*phase11.rate.atK p s)) := by
  have a := ((curve phase12 5 f).plus (Bucket.mul (Bucket.mul (Valid.lit (n:=5) f 2) (curve phase5 5 f)) (curve phase11.rate 5 f))).zero checkT1
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkT2 : zeroCheck (phase13.code.plus (trim 5 (Bucket.product 5 (trim 5 (Bucket.product 5 (PackT.Data.lit 2) phase5.code)) phase12.rate.code)))=true := by decide +kernel
theorem moveT2 (f : Frame O s (point p s)) :
    Small O s 5 (phase13.atK p s+((2*phase5.atK p s)*phase12.rate.atK p s)) := by
  have a := ((curve phase13 5 f).plus (Bucket.mul (Bucket.mul (Valid.lit (n:=5) f 2) (curve phase5 5 f)) (curve phase12.rate 5 f))).zero checkT2
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkT3 : zeroCheck (phase14.code.plus (trim 5 (Bucket.product 5 (trim 5 (Bucket.product 5 (PackT.Data.lit 2) phase5.code)) phase13.rate.code)))=true := by decide +kernel
theorem moveT3 (f : Frame O s (point p s)) :
    Small O s 5 (phase14.atK p s+((2*phase5.atK p s)*phase13.rate.atK p s)) := by
  have a := ((curve phase14 5 f).plus (Bucket.mul (Bucket.mul (Valid.lit (n:=5) f 2) (curve phase5 5 f)) (curve phase13.rate 5 f))).zero checkT3
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

end QSR.Integration.Ord.AxisField.Lower.FastGj
