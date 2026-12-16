import SliceJ0Gj
import SliceJ1Gj
import SliceJ2Gj
import SliceJ3Gj
import SliceJ4Gj
import SliceJ5Gj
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

theorem gluedJ : zeroCheck (runCode (.sub (FastGi.unitJ.term bump)
    ((layer bodyJ0 bodyJ1 bodyJ2 bodyJ3 bodyJ4 bodyJ5).term bump)))=true := by decide +kernel
theorem foldedJ : zeroCheck ((((((((outJ0.mono 0).code.plus (outJ1.mono 1).code).plus (outJ2.mono 2).code).plus (outJ3.mono 3).code).plus (outJ4.mono 4).code).plus (outJ5.mono 5).code).plus (fault4.mono 4).code.neg).plus (fault5.mono 5).code.neg)=true := by decide +kernel
theorem residualJ (f : Frame O s (point p s)) : Small O s 5 (((FastGi.unitJ.read (fun i=>(guide i).atK p s))-(fault4.mono 4).atK p s)-(fault5.mono 5).atK p s) := by
  have A := ((((((((curve (outJ0.mono 0) 5 f).plus (curve (outJ1.mono 1) 5 f)).plus (curve (outJ2.mono 2) 5 f)).plus (curve (outJ3.mono 3) 5 f)).plus (curve (outJ4.mono 4) 5 f)).plus (curve (outJ5.mono 5) 5 f)).plus (curve (fault4.mono 4) 5 f).neg).plus (curve (fault5.mono 5) 5 f).neg).zero foldedJ
  rw [Curve.mono_eq 0 outJ0] at A
  rw [Curve.mono_eq 1 outJ1] at A
  rw [Curve.mono_eq 2 outJ2] at A
  rw [Curve.mono_eq 3 outJ3] at A
  rw [Curve.mono_eq 4 outJ4] at A
  rw [Curve.mono_eq 5 outJ5] at A
  have B := ((((((projectedJ0 f).add (projectedJ1 f)).add (projectedJ2 f)).add
    (projectedJ3 f)).add (projectedJ4 f)).add (projectedJ5 f)).add A
  rw [rewrite_row _ _ gluedJ,layer_read,initial]
  convert B using 1
  ring

end QSR.Integration.Ord.AxisField.Lower.FastGj
