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

noncomputable def bodyH4 : Expr68 := (.add (.add (.mul (.lit 5814) (.pow (.atom 1) 3)) (.add (.mul (.lit 3026240) (.pow (.atom 1) 2)) (.mul (.atom 5) (.add (.mul (.neg (.lit 19044)) (.mul (.atom 5) (.pow (.atom 1) 3))) (.mul (.neg (.lit 12240)) (.mul (.atom 4) (.pow (.atom 1) 3))))))) (.add (.mul (.atom 10) (.add (.mul (.neg (.lit 463344)) (.pow (.atom 1) 2)) (.mul (.lit 17820) (.mul (.atom 10) (.pow (.atom 1) 2))))) (.add (.mul (.neg (.lit 14328)) (.mul (.pow (.atom 1) 3) (.pow (.atom 4) 2))) (.mul (.lit 828) (.mul (.atom 6) (.pow (.atom 1) 3))))))
noncomputable def outH4 : Curve := ⟨(.add (.mul (.pow (.atom 3) 2) (.add (.lit 9078720) (.add (.mul (.neg (.lit 58185)) (.atom 3)) (.mul (.atom 5) (.add (.neg (.lit 1390032)) (.mul (.lit 53460) (.atom 5))))))) (.mul (.atom 1) (.mul (.pow (.atom 3) 2) (.add (.add (.lit 25076949520) (.mul (.atom 3) (.add (.add (.lit 1635564) (.mul (.lit 24084) (.atom 3))) (.add (.mul (.lit 24084) (.atom 4)) (.mul (.atom 5) (.add (.neg (.lit 1315638)) (.mul (.lit 170964) (.atom 5)))))))) (.add (.mul (.atom 4) (.add (.lit 48303612) (.mul (.atom 5) (.add (.neg (.lit 3020454)) (.mul (.neg (.lit 53460)) (.atom 5)))))) (.mul (.atom 5) (.add (.neg (.lit 981280496)) (.mul (.atom 5) (.add (.neg (.lit 387036972)) (.mul (.atom 5) (.add (.lit 38064240) (.mul (.neg (.lit 1069200)) (.atom 5))))))))))))), 3⟩
theorem checkH4 : zeroCheck ((Bucket.program (fun i=>(guide i).code) 1 bodyH4).plus outH4.code.neg)=true :=
  by decide +kernel

theorem projectedH4 (f : Frame O s (point p s)) :
    Small O s 5 (s^4*(bodyH4.read (fun j=>(guide j).atK p s)-outH4.atK p s)) := by
  refine lift5 (n:=4) (by decide) f ?_
  have v := Bucket.eval (n:=1) (X:=fun i=>(guide i).atK p s) (ρ:=fun i=>(guide i).code)
    (fun i=>curve (guide i) 1 f) bodyH4
  simpa only [sub_eq_add_neg] using (v.plus (curve outH4 1 f).neg).zero checkH4

end QSR.Integration.Ord.AxisField.Lower.FastGj
