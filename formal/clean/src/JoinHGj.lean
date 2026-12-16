import TestHGi
import SliceH0Gj
import SliceH1Gj
import SliceH2Gj
import SliceH3Gj
import SliceH4Gj
import SliceH5Gj
import LayerGj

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

theorem gluedH : zeroCheck (runCode (.sub (FastGi.unitH.term bump)
    ((layer bodyH0 bodyH1 bodyH2 bodyH3 bodyH4 bodyH5).term bump)))=true := by decide +kernel
theorem foldedH : zeroCheck ((((((outH0.mono 0).code.plus (outH1.mono 1).code).plus (outH2.mono 2).code).plus (outH3.mono 3).code).plus (outH4.mono 4).code).plus (outH5.mono 5).code)=true := by decide +kernel
theorem residualH (f : Frame O s (point p s)) : Small O s 5 (FastGi.unitH.read (fun i=>(guide i).atK p s)) := by
  have A := ((((((curve (outH0.mono 0) 5 f).plus (curve (outH1.mono 1) 5 f)).plus (curve (outH2.mono 2) 5 f)).plus (curve (outH3.mono 3) 5 f)).plus (curve (outH4.mono 4) 5 f)).plus (curve (outH5.mono 5) 5 f)).zero foldedH
  rw [Curve.mono_eq 0 outH0] at A
  rw [Curve.mono_eq 1 outH1] at A
  rw [Curve.mono_eq 2 outH2] at A
  rw [Curve.mono_eq 3 outH3] at A
  rw [Curve.mono_eq 4 outH4] at A
  rw [Curve.mono_eq 5 outH5] at A
  have B := ((((((projectedH0 f).add (projectedH1 f)).add (projectedH2 f)).add
    (projectedH3 f)).add (projectedH4 f)).add (projectedH5 f)).add A
  rw [rewrite_row _ _ gluedH,layer_read,initial]
  convert B using 1
  ring

end QSR.Integration.Ord.AxisField.Lower.FastGj
