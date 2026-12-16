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

noncomputable def bodyJ5 : Expr68 := (.add (.add (.add (.mul (.lit 15649488) (.pow (.atom 1) 3)) (.mul (.lit 2162272000) (.pow (.atom 1) 2))) (.add (.mul (.atom 5) (.add (.mul (.neg (.lit 69743520)) (.mul (.atom 5) (.pow (.atom 1) 3))) (.mul (.neg (.lit 33647040)) (.mul (.atom 4) (.pow (.atom 1) 3))))) (.mul (.atom 10) (.add (.add (.mul (.neg (.lit 466636800)) (.pow (.atom 1) 2)) (.add (.mul (.neg (.lit 1230336)) (.pow (.atom 1) 3)) (.mul (.atom 5) (.add (.mul (.lit 2842560) (.mul (.atom 4) (.pow (.atom 1) 3))) (.mul (.lit 5817312) (.mul (.atom 5) (.pow (.atom 1) 3))))))) (.add (.mul (.atom 10) (.add (.mul (.lit 36217440) (.pow (.atom 1) 2)) (.mul (.neg (.lit 970272)) (.mul (.atom 10) (.pow (.atom 1) 2))))) (.add (.mul (.neg (.lit 317088)) (.mul (.atom 6) (.pow (.atom 1) 3))) (.mul (.lit 1047168) (.mul (.pow (.atom 1) 3) (.pow (.atom 4) 2))))))))) (.add (.add (.mul (.atom 11) (.add (.mul (.neg (.lit 1414368)) (.mul (.atom 5) (.pow (.atom 1) 3))) (.mul (.neg (.lit 91584)) (.mul (.atom 4) (.pow (.atom 1) 3))))) (.mul (.neg (.lit 14353920)) (.mul (.pow (.atom 1) 3) (.pow (.atom 4) 2)))) (.add (.mul (.lit 99360) (.mul (.atom 12) (.pow (.atom 1) 3))) (.mul (.lit 3780000) (.mul (.atom 6) (.pow (.atom 1) 3))))))
noncomputable def outJ5 : Curve := ⟨(.mul (.pow (.atom 3) 2) (.add (.lit 2162272000) (.add (.mul (.atom 3) (.add (.neg (.lit 32963832)) (.mul (.lit 2692440) (.atom 5)))) (.mul (.atom 5) (.add (.neg (.lit 466636800)) (.mul (.atom 5) (.add (.lit 36217440) (.mul (.neg (.lit 970272)) (.atom 5))))))))), 1⟩
theorem checkJ5 : zeroCheck ((program (fun i=>(guide i).code) bodyJ5 0).plus outJ5.code.neg)=true :=
  by decide +kernel

theorem projectedJ5 (f : Frame O s (point p s)) :
    Small O s 5 (s^5*(bodyJ5.read (fun j=>(guide j).atK p s)-outJ5.atK p s)) := by
  refine lift5 (n:=5) (by decide) f ?_
  have v := FastGj.eval (X:=fun i=>(guide i).atK p s) (ρ:=fun i=>(guide i).code)
    (fun n i=>curve (guide i) n f) (initial p s) bodyJ5 0
  simpa only [sub_eq_add_neg] using (v.plus (curve outJ5 0 f).neg).zero checkJ5

end QSR.Integration.Ord.AxisField.Lower.FastGj
