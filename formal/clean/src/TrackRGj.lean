import TestRGi
import FaultGj
import EvalGj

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

theorem testCurveR : zeroCheck ((program (fun i=>(guide i).code) FastGi.unitR 5).plus (fault3.mono 3).code.neg)=true := by decide +kernel

theorem residualR (f : Frame O s (point p s)) : Small O s 5 ((FastGi.unitR.read (fun i=>(guide i).atK p s))-(fault3.mono 3).atK p s) := by
  have z := ((FastGj.eval (X:=fun i=>(guide i).atK p s) (ρ:=fun i=>(guide i).code) (fun n i=>curve (guide i) n f) (initial p s) FastGi.unitR 5).plus (curve (fault3.mono 3) 5 f).neg).zero testCurveR
  simpa only [sub_eq_add_neg] using z

end QSR.Integration.Ord.AxisField.Lower.FastGj
