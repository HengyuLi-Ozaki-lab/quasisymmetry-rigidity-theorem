import TestRGg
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

theorem testCurveR : zeroCheck (program (fun i=>(guide i).code) unitR)=true := by decide +kernel

theorem residualR (f : Frame O s (point p s)) : Small O s (unitR.read (fun i=>(guide i).atK p s)) := by
  have z := (Taylor.eval (fun i=>(guide i).valid f) unitR).zero testCurveR
  simpa only [sub_eq_add_neg] using z

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastGg
