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

theorem checkX0 : zeroCheck (phase6.code.plus (trim 5 (Bucket.product 5 (trim 5 (Bucket.product 5 (PackT.Data.lit 2) phase5.code)) phase5.rate.code)))=true := by decide +kernel
theorem moveX0 (f : Frame O s (point p s)) :
    Small O s 5 (phase6.atK p s+((2*phase5.atK p s)*phase5.rate.atK p s)) := by
  have a := ((curve phase6 5 f).plus (Bucket.mul (Bucket.mul (Valid.lit (n:=5) f 2) (curve phase5 5 f)) (curve phase5.rate 5 f))).zero checkX0
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkX1 : zeroCheck (phase7.code.plus (trim 5 (Bucket.product 5 (trim 5 (Bucket.product 5 (PackT.Data.lit 2) phase5.code)) phase6.rate.code)))=true := by decide +kernel
theorem moveX1 (f : Frame O s (point p s)) :
    Small O s 5 (phase7.atK p s+((2*phase5.atK p s)*phase6.rate.atK p s)) := by
  have a := ((curve phase7 5 f).plus (Bucket.mul (Bucket.mul (Valid.lit (n:=5) f 2) (curve phase5 5 f)) (curve phase6.rate 5 f))).zero checkX1
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkX2 : zeroCheck (phase8.code.plus (trim 5 (Bucket.product 5 (trim 5 (Bucket.product 5 (PackT.Data.lit 2) phase5.code)) phase7.rate.code)))=true := by decide +kernel
theorem moveX2 (f : Frame O s (point p s)) :
    Small O s 5 (phase8.atK p s+((2*phase5.atK p s)*phase7.rate.atK p s)) := by
  have a := ((curve phase8 5 f).plus (Bucket.mul (Bucket.mul (Valid.lit (n:=5) f 2) (curve phase5 5 f)) (curve phase7.rate 5 f))).zero checkX2
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkX3 : zeroCheck (phase9.code.plus (trim 5 (Bucket.product 5 (trim 5 (Bucket.product 5 (PackT.Data.lit 2) phase5.code)) phase8.rate.code)))=true := by decide +kernel
theorem moveX3 (f : Frame O s (point p s)) :
    Small O s 5 (phase9.atK p s+((2*phase5.atK p s)*phase8.rate.atK p s)) := by
  have a := ((curve phase9 5 f).plus (Bucket.mul (Bucket.mul (Valid.lit (n:=5) f 2) (curve phase5 5 f)) (curve phase8.rate 5 f))).zero checkX3
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

end QSR.Integration.Ord.AxisField.Lower.FastGj
