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

noncomputable def bodyH3 : Expr68 := (.add (.add (.add (.mul (.lit 176649) (.pow (.atom 1) 2)) (.mul (.lit 14268800) (.atom 1))) (.add (.mul (.atom 5) (.add (.mul (.neg (.lit 168336)) (.mul (.atom 4) (.pow (.atom 1) 2))) (.mul (.neg (.lit 167412)) (.mul (.atom 5) (.pow (.atom 1) 2))))) (.mul (.atom 10) (.add (.add (.mul (.neg (.lit 2891000)) (.atom 1)) (.add (.mul (.neg (.lit 13428)) (.pow (.atom 1) 2)) (.mul (.atom 5) (.add (.mul (.lit 9720) (.mul (.atom 5) (.pow (.atom 1) 2))) (.mul (.lit 11808) (.mul (.atom 4) (.pow (.atom 1) 2))))))) (.add (.mul (.atom 10) (.add (.mul (.lit 195132) (.atom 1)) (.mul (.neg (.lit 4104)) (.mul (.atom 1) (.atom 10))))) (.add (.mul (.lit 3960) (.mul (.atom 6) (.pow (.atom 1) 2))) (.mul (.lit 32904) (.mul (.pow (.atom 1) 2) (.pow (.atom 4) 2))))))))) (.add (.add (.mul (.atom 11) (.add (.mul (.neg (.lit 11232)) (.mul (.atom 5) (.pow (.atom 1) 2))) (.mul (.neg (.lit 6408)) (.mul (.atom 4) (.pow (.atom 1) 2))))) (.mul (.neg (.lit 428568)) (.mul (.pow (.atom 1) 2) (.pow (.atom 4) 2)))) (.add (.mul (.neg (.lit 45444)) (.mul (.atom 6) (.pow (.atom 1) 2))) (.mul (.lit 2124) (.mul (.atom 12) (.pow (.atom 1) 2))))))
noncomputable def outH3 : Curve := ⟨(.add (.mul (.atom 3) (.add (.lit 591755673600) (.add (.mul (.atom 3) (.add (.neg (.lit 15673927680)) (.mul (.lit 1153336320) (.atom 5)))) (.mul (.atom 5) (.add (.neg (.lit 119895552000)) (.mul (.atom 5) (.add (.lit 8092514304) (.mul (.neg (.lit 170201088)) (.atom 5))))))))) (.mul (.atom 1) (.add (.mul (.atom 3) (.add (.add (.lit 2162982366720000) (.mul (.atom 3) (.add (.add (.neg (.lit 31386149222400)) (.mul (.atom 3) (.add (.lit 16205495040) (.mul (.lit 4168060416) (.atom 5))))) (.add (.mul (.atom 4) (.add (.neg (.lit 57457983744)) (.mul (.neg (.lit 1052186112)) (.atom 5)))) (.mul (.atom 5) (.add (.neg (.lit 1183819359744)) (.mul (.atom 5) (.add (.lit 403239969792) (.mul (.neg (.lit 17948749824)) (.atom 5)))))))))) (.add (.mul (.atom 4) (.add (.lit 4166370432000) (.mul (.atom 5) (.add (.neg (.lit 502481968128)) (.mul (.atom 5) (.add (.lit 9650949120) (.mul (.lit 255301632) (.atom 5)))))))) (.mul (.atom 5) (.add (.neg (.lit 210251445626880)) (.mul (.atom 5) (.add (.neg (.lit 28918521870336)) (.mul (.atom 5) (.add (.lit 5204861577216) (.mul (.atom 5) (.add (.neg (.lit 277246623744)) (.mul (.lit 5106032640) (.atom 5))))))))))))) (.mul (.atom 3) (.mul (.atom 1) (.add (.add (.neg (.lit 230419814709761600)) (.mul (.atom 3) (.add (.add (.lit 64008573724099200) (.mul (.atom 3) (.add (.add (.neg (.lit 214953849604620)) (.mul (.atom 3) (.add (.lit 137850897492) (.mul (.lit 28333086552) (.atom 5))))) (.add (.mul (.atom 4) (.add (.neg (.lit 185983702776)) (.mul (.atom 5) (.add (.lit 60156459864) (.mul (.neg (.lit 4174370640)) (.atom 5)))))) (.mul (.atom 5) (.add (.neg (.lit 8968004302500)) (.mul (.atom 5) (.add (.lit 4280702620824) (.mul (.neg (.lit 234299013696)) (.atom 5)))))))))) (.add (.mul (.atom 4) (.add (.neg (.lit 480900747274920)) (.add (.mul (.atom 4) (.add (.neg (.lit 1126063272429)) (.mul (.atom 5) (.add (.lit 46332387666) (.mul (.lit 834874128) (.atom 5)))))) (.mul (.atom 5) (.add (.neg (.lit 22069655193276)) (.mul (.atom 5) (.add (.lit 10399428618840) (.mul (.atom 5) (.add (.neg (.lit 718523830656)) (.mul (.lit 17535191040) (.atom 5))))))))))) (.mul (.atom 5) (.add (.neg (.lit 13727327369401296)) (.mul (.atom 5) (.add (.neg (.lit 606196077087924)) (.mul (.atom 5) (.add (.lit 290690186015304) (.mul (.atom 5) (.add (.neg (.lit 21439870653312)) (.mul (.lit 522576779904) (.atom 5)))))))))))))) (.add (.mul (.atom 4) (.add (.lit 33990220340170080) (.add (.mul (.atom 4) (.add (.lit 65513670197724) (.mul (.atom 5) (.add (.neg (.lit 10001243355444)) (.mul (.atom 5) (.add (.lit 471370918212) (.mul (.atom 5) (.add (.neg (.lit 3935661048)) (.mul (.neg (.lit 167541696)) (.atom 5)))))))))) (.mul (.atom 5) (.add (.neg (.lit 2260074442871952)) (.mul (.atom 5) (.add (.neg (.lit 679623738892560)) (.mul (.atom 5) (.add (.lit 113702310348336) (.mul (.atom 5) (.add (.neg (.lit 7403447840544)) (.mul (.atom 5) (.add (.lit 240114637440) (.mul (.neg (.lit 3350833920)) (.atom 5))))))))))))))) (.mul (.atom 5) (.add (.lit 1101770541179754880) (.mul (.atom 5) (.add (.neg (.lit 157134821814877200)) (.mul (.atom 5) (.add (.neg (.lit 8922583880230608)) (.mul (.atom 5) (.add (.lit 3367051700901840) (.mul (.atom 5) (.add (.neg (.lit 284260403440800)) (.mul (.atom 5) (.add (.lit 10633617574272) (.mul (.neg (.lit 154840439808)) (.atom 5))))))))))))))))))))), 41472⟩
theorem checkH3 : zeroCheck ((Bucket.program (fun i=>(guide i).code) 2 bodyH3).plus outH3.code.neg)=true :=
  by decide +kernel

theorem projectedH3 (f : Frame O s (point p s)) :
    Small O s 5 (s^3*(bodyH3.read (fun j=>(guide j).atK p s)-outH3.atK p s)) := by
  refine lift5 (n:=3) (by decide) f ?_
  have v := Bucket.eval (n:=2) (X:=fun i=>(guide i).atK p s) (ρ:=fun i=>(guide i).code)
    (fun i=>curve (guide i) 2 f) bodyH3
  simpa only [sub_eq_add_neg] using (v.plus (curve outH3 2 f).neg).zero checkH3

end QSR.Integration.Ord.AxisField.Lower.FastGj
