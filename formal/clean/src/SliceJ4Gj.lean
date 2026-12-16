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

noncomputable def bodyJ4 : Expr68 := (.add (.add (.add (.mul (.lit 283392) (.pow (.atom 1) 3)) (.mul (.lit 211018080) (.pow (.atom 1) 2))) (.add (.mul (.lit 5378240000) (.atom 1)) (.add (.mul (.atom 5) (.add (.mul (.atom 5) (.add (.add (.mul (.neg (.lit 519792000)) (.pow (.atom 1) 2)) (.mul (.neg (.lit 1119312)) (.pow (.atom 1) 3))) (.add (.mul (.atom 5) (.add (.mul (.neg (.lit 1268784)) (.mul (.atom 4) (.pow (.atom 1) 3))) (.mul (.lit 2701296) (.mul (.atom 5) (.pow (.atom 1) 3))))) (.mul (.lit 1271808) (.mul (.pow (.atom 1) 3) (.pow (.atom 4) 2)))))) (.mul (.atom 4) (.add (.mul (.neg (.lit 410659200)) (.pow (.atom 1) 2)) (.add (.mul (.neg (.lit 1113696)) (.pow (.atom 1) 3)) (.mul (.lit 1169856) (.mul (.pow (.atom 1) 3) (.pow (.atom 4) 2)))))))) (.mul (.atom 6) (.add (.add (.mul (.lit 10800) (.pow (.atom 1) 3)) (.mul (.lit 20697600) (.pow (.atom 1) 2))) (.add (.mul (.atom 5) (.add (.mul (.neg (.lit 1893024)) (.mul (.atom 5) (.pow (.atom 1) 3))) (.mul (.lit 843696) (.mul (.atom 4) (.pow (.atom 1) 3))))) (.add (.mul (.neg (.lit 203904)) (.mul (.pow (.atom 1) 3) (.pow (.atom 4) 2))) (.mul (.lit 122256) (.mul (.atom 6) (.pow (.atom 1) 3)))))))))) (.add (.add (.mul (.atom 7) (.add (.mul (.neg (.lit 38448)) (.mul (.atom 4) (.pow (.atom 1) 3))) (.mul (.lit 17280) (.mul (.atom 5) (.pow (.atom 1) 3))))) (.add (.mul (.atom 10) (.add (.add (.mul (.neg (.lit 1207360000)) (.atom 1)) (.add (.mul (.neg (.lit 31526208)) (.pow (.atom 1) 2)) (.mul (.atom 5) (.add (.mul (.lit 68977440) (.mul (.atom 4) (.pow (.atom 1) 2))) (.mul (.lit 85629600) (.mul (.atom 5) (.pow (.atom 1) 2))))))) (.add (.mul (.atom 10) (.add (.add (.mul (.lit 1354752) (.pow (.atom 1) 2)) (.add (.mul (.lit 121833600) (.atom 1)) (.mul (.atom 5) (.add (.mul (.neg (.lit 3938112)) (.mul (.atom 5) (.pow (.atom 1) 2))) (.mul (.neg (.lit 3071952)) (.mul (.atom 4) (.pow (.atom 1) 2))))))) (.add (.mul (.atom 10) (.add (.mul (.neg (.lit 5372640)) (.atom 1)) (.mul (.lit 70416) (.mul (.atom 1) (.atom 10))))) (.add (.mul (.neg (.lit 990144)) (.mul (.pow (.atom 1) 2) (.pow (.atom 4) 2))) (.mul (.lit 241920) (.mul (.atom 6) (.pow (.atom 1) 2))))))) (.add (.mul (.neg (.lit 4888800)) (.mul (.atom 6) (.pow (.atom 1) 2))) (.mul (.lit 27256320) (.mul (.pow (.atom 1) 2) (.pow (.atom 4) 2))))))) (.mul (.atom 11) (.add (.add (.mul (.atom 10) (.add (.mul (.lit 54864) (.mul (.atom 4) (.pow (.atom 1) 2))) (.mul (.lit 2714688) (.mul (.atom 5) (.pow (.atom 1) 2))))) (.mul (.neg (.lit 33233760)) (.mul (.atom 5) (.pow (.atom 1) 2)))) (.add (.mul (.neg (.lit 1386000)) (.mul (.atom 4) (.pow (.atom 1) 2))) (.mul (.neg (.lit 114480)) (.mul (.atom 11) (.pow (.atom 1) 2)))))))) (.add (.mul (.atom 12) (.add (.mul (.lit 2469600) (.pow (.atom 1) 2)) (.mul (.neg (.lit 150336)) (.mul (.atom 10) (.pow (.atom 1) 2))))) (.add (.mul (.pow (.atom 4) 2) (.add (.mul (.neg (.lit 201331200)) (.pow (.atom 1) 2)) (.add (.mul (.neg (.lit 528768)) (.pow (.atom 1) 3)) (.mul (.lit 171072) (.mul (.pow (.atom 1) 3) (.pow (.atom 4) 2)))))) (.mul (.lit 25488) (.mul (.atom 8) (.pow (.atom 1) 3)))))))
noncomputable def outJ4 : Curve := ⟨(.add (.mul (.atom 3) (.add (.lit 48404160000) (.add (.mul (.atom 3) (.add (.neg (.lit 2930316480)) (.add (.mul (.lit 19197) (.atom 3)) (.mul (.atom 5) (.add (.lit 464636088) (.mul (.neg (.lit 19403064)) (.atom 5))))))) (.mul (.atom 5) (.add (.neg (.lit 10866240000)) (.mul (.atom 5) (.add (.lit 1096502400) (.mul (.atom 5) (.add (.neg (.lit 48353760)) (.mul (.lit 633744) (.atom 5))))))))))) (.mul (.atom 3) (.mul (.atom 1) (.add (.add (.lit 196033006400000) (.mul (.atom 3) (.add (.add (.neg (.lit 10618069901880)) (.mul (.atom 3) (.add (.add (.lit 6246428454) (.mul (.neg (.lit 1793097)) (.atom 3))) (.add (.mul (.neg (.lit 1793097)) (.atom 4)) (.mul (.atom 5) (.add (.lit 754122798) (.mul (.neg (.lit 108683208)) (.atom 5)))))))) (.add (.mul (.atom 4) (.add (.neg (.lit 20408787378)) (.mul (.atom 5) (.add (.lit 1153888740) (.mul (.lit 42751476) (.atom 5)))))) (.mul (.atom 5) (.add (.lit 414109270764) (.mul (.atom 5) (.add (.lit 169085104776) (.mul (.atom 5) (.add (.neg (.lit 16509621528)) (.mul (.lit 469759824) (.atom 5)))))))))))) (.add (.mul (.atom 4) (.add (.lit 377601840000) (.mul (.atom 5) (.add (.neg (.lit 70773796800)) (.mul (.atom 5) (.add (.lit 3944377080) (.mul (.atom 5) (.add (.neg (.lit 15559776)) (.mul (.neg (.lit 1267488)) (.atom 5)))))))))) (.mul (.atom 5) (.add (.neg (.lit 32155267648000)) (.mul (.atom 5) (.add (.neg (.lit 1333804264800)) (.mul (.atom 5) (.add (.lit 657440607600) (.mul (.atom 5) (.add (.neg (.lit 56442046752)) (.mul (.atom 5) (.add (.lit 2023517376) (.mul (.neg (.lit 25349760)) (.atom 5))))))))))))))))), 9⟩
theorem checkJ4 : zeroCheck ((program (fun i=>(guide i).code) bodyJ4 1).plus outJ4.code.neg)=true :=
  by decide +kernel

theorem projectedJ4 (f : Frame O s (point p s)) :
    Small O s 5 (s^4*(bodyJ4.read (fun j=>(guide j).atK p s)-outJ4.atK p s)) := by
  refine lift5 (n:=4) (by decide) f ?_
  have v := FastGj.eval (X:=fun i=>(guide i).atK p s) (ρ:=fun i=>(guide i).code)
    (fun n i=>curve (guide i) n f) (initial p s) bodyJ4 1
  simpa only [sub_eq_add_neg] using (v.plus (curve outJ4 1 f).neg).zero checkJ4

end QSR.Integration.Ord.AxisField.Lower.FastGj
