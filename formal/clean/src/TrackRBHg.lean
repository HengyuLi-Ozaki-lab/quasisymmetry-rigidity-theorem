import RowsBHg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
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
  have z := (FastGg.Taylor.eval (fun i=>(guide i).valid f) unitR).zero testCurveR
  simpa only [sub_eq_add_neg] using z

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastHgB
end
