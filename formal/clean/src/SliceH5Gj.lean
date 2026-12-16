import BucketGj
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

noncomputable def bodyH5 : Expr68 := (.add (.mul (.lit 180768) (.pow (.atom 1) 3)) (.mul (.neg (.lit 14472)) (.mul (.atom 10) (.pow (.atom 1) 3))))
noncomputable def outH5 : Curve := ⟨(.mul (.pow (.atom 3) 3) (.add (.lit 180768) (.mul (.neg (.lit 14472)) (.atom 5)))), 1⟩
theorem checkH5 : zeroCheck ((Bucket.program (fun i=>(guide i).code) 0 bodyH5).plus outH5.code.neg)=true :=
  by decide +kernel

theorem projectedH5 (f : Frame O s (point p s)) :
    Small O s 5 (s^5*(bodyH5.read (fun j=>(guide j).atK p s)-outH5.atK p s)) := by
  refine lift5 (n:=5) (by decide) f ?_
  have v := Bucket.eval (n:=0) (X:=fun i=>(guide i).atK p s) (ρ:=fun i=>(guide i).code)
    (fun i=>curve (guide i) 0 f) bodyH5
  simpa only [sub_eq_add_neg] using (v.plus (curve outH5 0 f).neg).zero checkH5

end QSR.Integration.Ord.AxisField.Lower.FastGj
