import PathGg
import CenterGg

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
open FastGe

theorem tip (p : Params) (n d : ℕ) (e : Expr68) :
    (Curve.mk (.add (.lit n) (.mul (.atom 1) e)) d).start p=(n:ℂ)/d := by
  change ((n:ℂ)+0*e.read (seed p))/d=_
  rw [zero_mul,add_zero]

theorem dip (p : Params) (d : ℕ) (e : Expr68) :
    (Curve.mk (.mul (.atom 1) e) d).start p=0 := by
  change 0*e.read (seed p)/d=0
  rw [zero_mul,zero_div]

theorem start4 (p : Params) : phase4.start p=1 := by
  unfold phase4;rw [tip];norm_num

theorem start5 (p : Params) : phase5.start p=7/16 := by
  unfold phase5;rw [tip];norm_num

theorem start6 (p : Params) : phase6.start p=0 := by
  unfold phase6;rw [dip]

theorem start7 (p : Params) : phase7.start p=0 := by
  unfold phase7;rw [dip]

theorem start8 (p : Params) : phase8.start p=0 := by
  unfold phase8;rw [dip]

theorem start9 (p : Params) : phase9.start p=0 := by
  unfold phase9;rw [dip]

theorem start10 (p : Params) : phase10.start p=1 := by
  unfold phase10;rw [tip];norm_num

theorem start11 (p : Params) : phase11.start p=7/16 := by
  unfold phase11;rw [tip];norm_num

theorem start12 (p : Params) : phase12.start p=49/256 := by
  unfold phase12;rw [tip];norm_num

theorem start13 (p : Params) : phase13.start p=343/4096 := by
  unfold phase13;rw [tip];norm_num

theorem start14 (p : Params) : phase14.start p=2401/65536 := by
  unfold phase14;rw [tip];norm_num

theorem fixed2 : rigid fault2.body=true := by decide +kernel
theorem fixed3 : rigid fault3.body=true := by decide +kernel
theorem fixed4 : rigid fault4.body=true := by decide +kernel
theorem fixed5 : rigid fault5.body=true := by decide +kernel

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastGg
