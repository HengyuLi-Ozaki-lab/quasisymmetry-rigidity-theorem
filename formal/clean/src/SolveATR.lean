import CombineTR
import LineVTR
import LineATR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTR
open FaceZ





open CommonTQ Series0ax Labels0au
variable {F : Type} [Field F] [CharZero F]
variable {σ : ℕ→F} {d0 : Vec}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000000
set_option maxRecDepth 360000

noncomputable def sol0 : Term55 := (.div (.add (.mul (.neg (.lit 169)) (.atom 0)) (.add (.mul (.lit 4) (.mul (.atom 2) (.atom 6))) (.mul (.mul (.lit 2) (.atom 1)) (.mul (.atom 2) (.atom 0))))) (.mul (.lit 8) (.atom 0)))
noncomputable def mix0A : Term55 := (.div (.lit 703808928114919551) (.mul (.lit 2603771206816095426052096) (.atom 0)))
noncomputable def mix0C : Term55 := (.div (.lit 18555) (.lit 28952))

theorem test0 : linTest (tab0 PackT.Data.atom) (.sub (.atom 4) sol0)
    mix0A (.lit 0) mix0C lineR0 (.lit 0)=true := by decide +kernel

theorem take0 (f : Facts σ) : σ 4=ev σ sol0 :=
  step f (path0 f (base σ)) mix0A (.lit 0) mix0C (useR0 f) (pad σ) test0

noncomputable def tab1 (d : Vec) : Vec := tab0 (updateR d 4 sol0)
theorem path1 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab1 d) :=
  path0 f (amend f u (take0 f))

noncomputable def sol1 : Term55 := (.div (.add (.mul (.atom 0) (.add (.mul (.lit 24) (.atom 8)) (.add (.mul (.neg (.lit 157)) (.atom 5)) (.mul (.mul (.lit 3) (.atom 1)) (.mul (.atom 2) (.atom 5)))))) (.add (.mul (.lit 8) (.mul (.atom 2) (.atom 13))) (.mul (.mul (.neg (.lit 6)) (.atom 2)) (.mul (.atom 5) (.atom 6))))) (.mul (.lit 8) (.atom 0)))
noncomputable def mix1A : Term55 := (.div (.lit 1) (.mul (.lit 72) (.pow (.atom 0) 3)))

theorem test1 : linTest (tab1 PackT.Data.atom) (.sub (.atom 11) sol1)
    mix1A (.lit 0) (.lit 0) hit (.lit 0)=true := by decide +kernel

theorem take1 (f : Facts σ) : σ 11=ev σ sol1 :=
  step f (path1 f (base σ)) mix1A (.lit 0) (.lit 0) f.force (pad σ) test1

noncomputable def tab2 (d : Vec) : Vec := tab1 (updateR d 11 sol1)
theorem path2 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab2 d) :=
  path1 f (amend f u (take1 f))

noncomputable def sol2 : Term55 := (.div (.add (.mul (.atom 0) (.add (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.neg (.lit 1719025)) (.atom 0)) (.add (.mul (.mul (.lit 21714) (.atom 1)) (.mul (.atom 2) (.atom 0))) (.mul (.neg (.lit 86856)) (.mul (.atom 2) (.atom 6)))))) (.add (.add (.mul (.neg (.lit 1158080)) (.atom 9)) (.mul (.lit 3322242) (.atom 6))) (.add (.mul (.neg (.lit 173712)) (.pow (.atom 5) 2)) (.add (.mul (.neg (.lit 115808)) (.mul (.atom 3) (.atom 0))) (.mul (.lit 347424) (.atom 12))))))) (.add (.mul (.lit 70909012) (.atom 0)) (.mul (.lit 926464) (.mul (.atom 7) (.atom 0)))))) (.mul (.lit 86856) (.mul (.pow (.atom 2) 2) (.pow (.atom 6) 2)))) (.mul (.lit 347424) (.pow (.atom 0) 2)))
noncomputable def mix2A : Term55 := (.div (.lit 1892819053) (.mul (.lit 1553158165594112) (.pow (.atom 0) 4)))
noncomputable def mix2C : Term55 := (.div (.add (.mul (.atom 0) (.add (.lit 49735042186) (.add (.mul (.neg (.lit 426917151)) (.pow (.atom 15) 2)) (.mul (.neg (.lit 447670300)) (.mul (.atom 1) (.atom 2)))))) (.mul (.lit 179068120) (.mul (.atom 2) (.atom 6)))) (.mul (.lit 5029309824) (.atom 0)))

theorem test2 : linTest (tab2 PackT.Data.atom) (.sub (.atom 10) sol2)
    mix2A (.lit 0) mix2C lineG0 (.lit 0)=true := by decide +kernel

theorem take2 (f : Facts σ) : σ 10=ev σ sol2 :=
  step f (path2 f (base σ)) mix2A (.lit 0) mix2C (useG0 f) (pad σ) test2

noncomputable def tab3 (d : Vec) : Vec := tab2 (updateR d 10 sol2)
theorem path3 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab3 d) :=
  path2 f (amend f u (take2 f))

noncomputable def sol3 : Term55 := (.lit 0)
noncomputable def mix3A : Term55 := (.div (.lit 13771521) (.lit 3352873216))

theorem test3 : linTest (tab3 PackT.Data.atom) (.sub (.atom 17) sol3)
    mix3A (.lit 0) (.lit 0) lineV1 (.lit 0)=true := by decide +kernel

theorem take3 (f : Facts σ) : σ 17=ev σ sol3 :=
  step f (path3 f (base σ)) mix3A (.lit 0) (.lit 0) (useV1 f) (pad σ) test3

noncomputable def tab4 (d : Vec) : Vec := tab3 (updateR d 17 sol3)
theorem path4 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab4 d) :=
  path3 f (amend f u (take3 f))

noncomputable def sol4 : Term55 := (.div (.mul (.neg (.lit 115808)) (.atom 27)) (.lit 3711))

theorem test4 : linTest (tab4 PackT.Data.atom) (.sub (.atom 22) sol4)
    (.lit 1) (.lit 0) (.lit 0) lineU1 (.lit 0)=true := by decide +kernel

theorem take4 (f : Facts σ) : σ 22=ev σ sol4 :=
  step f (path4 f (base σ)) (.lit 1) (.lit 0) (.lit 0) (useU1 f) (pad σ) test4

noncomputable def tab5 (d : Vec) : Vec := tab4 (updateR d 22 sol4)
theorem path5 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab5 d) :=
  path4 f (amend f u (take4 f))

noncomputable def sol5 : Term55 := (.div (.add (.mul (.atom 15) (.add (.mul (.atom 0) (.add (.mul (.atom 1) (.add (.mul (.lit 518303) (.atom 0)) (.add (.mul (.mul (.neg (.lit 1237)) (.atom 1)) (.mul (.atom 2) (.atom 0))) (.mul (.lit 4948) (.mul (.atom 2) (.atom 6)))))) (.add (.add (.mul (.lit 79168) (.atom 9)) (.mul (.neg (.lit 378522)) (.atom 6))) (.add (.mul (.lit 2474) (.mul (.atom 3) (.atom 0))) (.add (.mul (.lit 2474) (.pow (.atom 5) 2)) (.mul (.neg (.lit 19792)) (.atom 12))))))) (.mul (.neg (.lit 4948)) (.mul (.atom 2) (.pow (.atom 6) 2))))) (.mul (.mul (.lit 493492) (.atom 2)) (.mul (.atom 5) (.pow (.atom 0) 2)))) (.mul (.lit 23823512) (.pow (.atom 0) 2)))
noncomputable def mix5A : Term55 := (.div (.neg (.lit 28943672962773989921841)) (.mul (.lit 7753871823854716396962152710144) (.atom 0)))
noncomputable def mix5B : Term55 := (.div (.mul (.lit 1076946603724678334434119) (.atom 15)) (.mul (.lit 448980194088483498249696490528178176) (.pow (.atom 0) 2)))
noncomputable def mix5C : Term55 := (.div (.add (.mul (.atom 0) (.add (.mul (.atom 15) (.add (.mul (.neg (.lit 59676591)) (.atom 32)) (.add (.mul (.neg (.lit 413145630)) (.mul (.atom 15) (.atom 27))) (.mul (.lit 27543042) (.atom 1))))) (.mul (.neg (.lit 4701683612)) (.atom 27)))) (.mul (.neg (.lit 22952535)) (.mul (.atom 6) (.atom 15)))) (.mul (.lit 86217289928) (.atom 0)))

theorem test5 : linTest (tab5 PackT.Data.atom) (.sub (.atom 27) sol5)
    mix5A mix5B mix5C lineR1 lineH1=true := by decide +kernel

theorem take5 (f : Facts σ) : σ 27=ev σ sol5 :=
  step f (path5 f (base σ)) mix5A mix5B mix5C (useR1 f) (useH1 f) test5

noncomputable def tab6 (d : Vec) : Vec := tab5 (updateR d 27 sol5)
theorem path6 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab6 d) :=
  path5 f (amend f u (take5 f))

noncomputable def sol6 : Term55 := (.div (.add (.mul (.atom 0) (.add (.mul (.atom 0) (.add (.add (.mul (.neg (.lit 38489325)) (.atom 1)) (.mul (.mul (.neg (.lit 689572)) (.atom 2)) (.mul (.atom 5) (.atom 15)))) (.add (.mul (.neg (.lit 354294)) (.atom 3)) (.mul (.lit 177147) (.mul (.pow (.atom 1) 2) (.atom 2)))))) (.add (.add (.mul (.neg (.lit 11337408)) (.atom 9)) (.mul (.lit 54206982) (.atom 6))) (.add (.mul (.neg (.lit 354294)) (.pow (.atom 5) 2)) (.add (.mul (.lit 2834352) (.atom 12)) (.mul (.mul (.neg (.lit 708588)) (.atom 1)) (.mul (.atom 2) (.atom 6)))))))) (.mul (.lit 708588) (.mul (.atom 2) (.pow (.atom 6) 2)))) (.mul (.lit 71470536) (.pow (.atom 0) 2)))
noncomputable def mix6A : Term55 := (.div (.mul (.lit 13481303616057258461727) (.atom 15)) (.mul (.lit 7753871823854716396962152710144) (.atom 0)))
noncomputable def mix6B : Term55 := (.div (.neg (.lit 51408746971171003209377763)) (.mul (.lit 448980194088483498249696490528178176) (.pow (.atom 0) 2)))
noncomputable def mix6C : Term55 := (.div (.add (.mul (.atom 0) (.add (.mul (.atom 15) (.add (.mul (.atom 15) (.add (.mul (.atom 1) (.add (.mul (.lit 34534052810553895) (.atom 0)) (.add (.mul (.mul (.neg (.lit 82420173772205)) (.atom 1)) (.mul (.atom 2) (.atom 0))) (.mul (.lit 329680695088820) (.mul (.atom 2) (.atom 6)))))) (.add (.add (.mul (.lit 5274891121421120) (.atom 9)) (.mul (.neg (.lit 25220573174294730)) (.atom 6))) (.add (.mul (.lit 164840347544410) (.mul (.atom 3) (.atom 0))) (.add (.mul (.lit 164840347544410) (.pow (.atom 5) 2)) (.mul (.neg (.lit 1318722780355280)) (.atom 12))))))) (.mul (.mul (.lit 32880918670325780) (.atom 2)) (.mul (.atom 5) (.atom 0))))) (.add (.mul (.lit 249321486365012880) (.mul (.atom 32) (.atom 0))) (.add (.mul (.neg (.lit 116830043923776588)) (.mul (.atom 1) (.atom 0))) (.mul (.lit 78306992587298520) (.atom 6)))))) (.mul (.mul (.neg (.lit 329680695088820)) (.atom 2)) (.mul (.pow (.atom 6) 2) (.pow (.atom 15) 2)))) (.mul (.lit 6161995923621561408) (.pow (.atom 0) 2)))

theorem test6 : linTest (tab6 PackT.Data.atom) (.sub (.atom 32) sol6)
    mix6A mix6B mix6C lineR1 lineH1=true := by decide +kernel

theorem take6 (f : Facts σ) : σ 32=ev σ sol6 :=
  step f (path6 f (base σ)) mix6A mix6B mix6C (useR1 f) (useH1 f) test6

noncomputable def tab7 (d : Vec) : Vec := tab6 (updateR d 32 sol6)
theorem path7 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab7 d) :=
  path6 f (amend f u (take6 f))

noncomputable def lineF1r : Term55 := (.div (.mul (.mul (.neg (.lit 174902715239750618982400)) (.pow (.atom 0) 3)) (.mul (.atom 2) (.atom 5))) (.lit 50730297100845903))
noncomputable def lineF1i : Term55 := (.div (.mul (.atom 0) (.add (.mul (.atom 0) (.add (.mul (.atom 0) (.add (.mul (.neg (.lit 5691624831676044800)) (.atom 1)) (.add (.mul (.neg (.lit 29074037747758080)) (.atom 3)) (.mul (.lit 14537018873879040) (.mul (.pow (.atom 1) 2) (.atom 2)))))) (.add (.add (.mul (.neg (.lit 930369207928258560)) (.atom 9)) (.mul (.lit 4448327775406986240) (.atom 6))) (.add (.mul (.lit 232592301982064640) (.atom 12)) (.add (.mul (.neg (.lit 29074037747758080)) (.pow (.atom 5) 2)) (.mul (.mul (.neg (.lit 58148075495516160)) (.atom 1)) (.mul (.atom 2) (.atom 6)))))))) (.mul (.lit 58148075495516160) (.mul (.atom 2) (.pow (.atom 6) 2))))) (.lit 4556749941691))
noncomputable def mixF1C : Term55 := (.div (.add (.mul (.atom 0) (.add (.mul (.atom 0) (.add (.mul (.atom 15) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.neg (.lit 89228367798440640)) (.atom 1)) (.add (.mul (.neg (.lit 311062812614400)) (.atom 3)) (.mul (.lit 217743968830080) (.mul (.pow (.atom 1) 2) (.atom 2)))))) (.add (.add (.mul (.lit 253858361374611840) (.atom 6)) (.mul (.lit 2488502500915200) (.atom 12))) (.add (.mul (.neg (.lit 9954010003660800)) (.atom 9)) (.add (.mul (.neg (.lit 311062812614400)) (.pow (.atom 5) 2)) (.mul (.mul (.neg (.lit 1368676375503360)) (.atom 1)) (.mul (.atom 2) (.atom 6)))))))) (.add (.mul (.neg (.lit 1265643786759339064)) (.atom 0)) (.mul (.lit 1212442162638784) (.mul (.atom 0) (.pow (.atom 15) 2)))))) (.add (.mul (.atom 6) (.add (.lit 7879186702698225376) (.add (.mul (.neg (.lit 4849768650555136)) (.pow (.atom 15) 2)) (.mul (.lit 497700500183040) (.mul (.atom 2) (.atom 3)))))) (.add (.add (.mul (.lit 449174701415193600) (.atom 12)) (.mul (.neg (.lit 1796698805660774400)) (.atom 9))) (.add (.mul (.neg (.lit 56146837676899200)) (.mul (.atom 0) (.atom 3))) (.mul (.neg (.lit 56146837676899200)) (.pow (.atom 5) 2))))))) (.add (.mul (.atom 3) (.add (.add (.mul (.lit 64638852461272320) (.atom 6)) (.mul (.lit 3981604001464320) (.atom 12))) (.add (.mul (.neg (.lit 15926416005857280)) (.atom 9)) (.add (.mul (.neg (.lit 248850250091520)) (.mul (.atom 0) (.atom 3))) (.mul (.neg (.lit 497700500183040)) (.pow (.atom 5) 2)))))) (.mul (.mul (.neg (.lit 123132176434950144)) (.atom 0)) (.mul (.atom 5) (.atom 15)))))) (.add (.mul (.atom 6) (.add (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.add (.mul (.neg (.lit 143275531490192640)) (.atom 6)) (.mul (.mul (.lit 2986203001098240) (.atom 1)) (.mul (.atom 2) (.atom 6)))) (.add (.mul (.neg (.lit 3981604001464320)) (.atom 12)) (.add (.mul (.lit 497700500183040) (.pow (.atom 5) 2)) (.mul (.lit 15926416005857280) (.atom 9)))))) (.mul (.lit 248850250091520) (.mul (.atom 3) (.atom 6))))) (.add (.add (.mul (.neg (.lit 5764332852295442656)) (.atom 6)) (.mul (.lit 4849768650555136) (.mul (.atom 6) (.pow (.atom 15) 2)))) (.add (.mul (.lit 2068443278760714240) (.atom 9)) (.add (.mul (.lit 64638852461272320) (.pow (.atom 5) 2)) (.mul (.neg (.lit 517110819690178560)) (.atom 12))))))) (.add (.mul (.atom 9) (.add (.mul (.lit 127411328046858240) (.atom 12)) (.add (.mul (.neg (.lit 15926416005857280)) (.pow (.atom 5) 2)) (.mul (.neg (.lit 254822656093716480)) (.atom 9))))) (.add (.mul (.lit 3981604001464320) (.mul (.pow (.atom 5) 2) (.atom 12))) (.add (.mul (.neg (.lit 15926416005857280)) (.pow (.atom 12) 2)) (.mul (.neg (.lit 248850250091520)) (.pow (.atom 5) 4)))))))) (.mul (.atom 0) (.add (.mul (.pow (.atom 15) 2) (.add (.add (.mul (.neg (.lit 508013266145650496)) (.mul (.atom 0) (.atom 1))) (.add (.mul (.neg (.lit 77596298408882176)) (.atom 9)) (.mul (.lit 371007301767467904) (.atom 6)))) (.add (.mul (.neg (.lit 2424884325277568)) (.mul (.atom 0) (.atom 3))) (.add (.mul (.neg (.lit 2424884325277568)) (.pow (.atom 5) 2)) (.mul (.lit 19399074602220544) (.atom 12)))))) (.add (.add (.mul (.lit 166599938992201053416) (.mul (.atom 0) (.atom 1))) (.add (.mul (.lit 27198782881810710016) (.atom 9)) (.mul (.neg (.lit 130044180653657457264)) (.atom 6)))) (.add (.mul (.lit 849961965056584688) (.mul (.atom 0) (.atom 3))) (.add (.mul (.lit 849961965056584688) (.pow (.atom 5) 2)) (.mul (.neg (.lit 6799695720452677504)) (.atom 12))))))))) (.mul (.atom 2) (.mul (.atom 5) (.add (.mul (.atom 0) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.neg (.lit 62590847090601984)) (.mul (.pow (.atom 1) 2) (.atom 2))) (.add (.mul (.neg (.lit 576729948191975424)) (.atom 1)) (.mul (.neg (.lit 35766198337486848)) (.atom 3))))) (.add (.add (.mul (.lit 3818041672526721024) (.atom 6)) (.mul (.lit 286129586699894784) (.atom 12))) (.add (.mul (.neg (.lit 35766198337486848)) (.pow (.atom 5) 2)) (.add (.mul (.neg (.lit 1144518346799579136)) (.atom 9)) (.mul (.mul (.lit 143064793349947392) (.atom 1)) (.mul (.atom 2) (.atom 6)))))))) (.mul (.lit 103339633935893757248) (.atom 0)))) (.mul (.neg (.lit 35766198337486848)) (.mul (.pow (.atom 2) 2) (.pow (.atom 6) 2)))))))) (.mul (.pow (.atom 2) 2) (.mul (.pow (.atom 6) 2) (.mul (.atom 15) (.add (.add (.mul (.neg (.lit 15055440130536960)) (.atom 6)) (.mul (.lit 7963208002928640) (.atom 9))) (.add (.mul (.lit 248850250091520) (.pow (.atom 5) 2)) (.add (.mul (.neg (.lit 1990802000732160)) (.atom 12)) (.mul (.mul (.neg (.lit 2488502500915200)) (.atom 1)) (.mul (.atom 2) (.atom 6))))))))))) (.mul (.mul (.lit 497700500183040) (.pow (.atom 2) 3)) (.mul (.pow (.atom 6) 4) (.atom 15)))) (.mul (.lit 13670249825073) (.atom 0)))

theorem testF1 : linTest (tab7 PackT.Data.atom) (.add lineF1r (.mul (.atom 15) lineF1i))
    (.lit 1) (.lit 0) mixF1C lineF1 (.lit 0)=true := by decide +kernel

theorem splitF1 (f : Facts σ) : ev σ lineF1r=0 ∧ ev σ lineF1i=0 :=
  splitStep f (path7 f (base σ)) mixF1C (useF1 f) (by decide) (by decide) testF1

theorem useF1r (f : Facts σ) : ev σ lineF1r=0 := (splitF1 f).1
theorem useF1i (f : Facts σ) : ev σ lineF1i=0 := (splitF1 f).2

noncomputable def sol7 : Term55 := (.lit 0)
noncomputable def mix7A : Term55 := (.div (.neg (.lit 50730297100845903)) (.mul (.lit 174902715239750618982400) (.mul (.pow (.atom 0) 3) (.atom 2))))

theorem test7 : linTest (tab7 PackT.Data.atom) (.sub (.atom 5) sol7)
    mix7A (.lit 0) (.lit 0) lineF1r (.lit 0)=true := by decide +kernel

theorem take7 (f : Facts σ) : σ 5=ev σ sol7 :=
  step f (path7 f (base σ)) mix7A (.lit 0) (.lit 0) (useF1r f) (pad σ) test7

noncomputable def tab8 (d : Vec) : Vec := tab7 (updateR d 5 sol7)
theorem path8 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab8 d) :=
  path7 f (amend f u (take7 f))

noncomputable def sol8 : Term55 := (.div (.add (.mul (.atom 0) (.add (.mul (.atom 0) (.add (.mul (.lit 169753655) (.atom 1)) (.add (.mul (.lit 867138) (.atom 3)) (.mul (.neg (.lit 433569)) (.mul (.pow (.atom 1) 2) (.atom 2)))))) (.add (.mul (.lit 27748416) (.atom 9)) (.add (.mul (.neg (.lit 132672114)) (.atom 6)) (.mul (.mul (.lit 1734276) (.atom 1)) (.mul (.atom 2) (.atom 6))))))) (.mul (.neg (.lit 1734276)) (.mul (.atom 2) (.pow (.atom 6) 2)))) (.mul (.lit 6937104) (.atom 0)))
noncomputable def mix8A : Term55 := (.div (.lit 4556749941691) (.mul (.lit 232592301982064640) (.pow (.atom 0) 2)))

theorem test8 : linTest (tab8 PackT.Data.atom) (.sub (.atom 12) sol8)
    mix8A (.lit 0) (.lit 0) lineF1i (.lit 0)=true := by decide +kernel

theorem take8 (f : Facts σ) : σ 12=ev σ sol8 :=
  step f (path8 f (base σ)) mix8A (.lit 0) (.lit 0) (useF1i f) (pad σ) test8

noncomputable def tab9 (d : Vec) : Vec := tab8 (updateR d 12 sol8)
theorem path9 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab9 d) :=
  path8 f (amend f u (take8 f))

noncomputable def sol9 : Term55 := (.div (.mul (.neg (.lit 36886259)) (.atom 1)) (.lit 2601414))
noncomputable def mix9A : Term55 := (.div (.mul (.neg (.lit 17035371477)) (.atom 15)) (.mul (.lit 16066297876428800) (.pow (.atom 0) 4)))
noncomputable def mix9C : Term55 := (.div (.add (.mul (.atom 1) (.add (.mul (.atom 0) (.add (.mul (.pow (.atom 15) 2) (.add (.neg (.lit 58114996919247)) (.add (.mul (.lit 1245978362475) (.mul (.atom 1) (.atom 2))) (.mul (.lit 68141485908) (.pow (.atom 15) 2))))) (.lit 1651288263240770))) (.mul (.mul (.neg (.lit 498391344990)) (.atom 2)) (.mul (.atom 6) (.pow (.atom 15) 2))))) (.mul (.lit 116457578580420) (.mul (.atom 3) (.atom 0)))) (.mul (.lit 3759373652934900) (.atom 0)))

theorem test9 : linTest (tab9 PackT.Data.atom) (.sub (.atom 3) sol9)
    mix9A (.lit 0) mix9C lineG1 (.lit 0)=true := by decide +kernel

theorem take9 (f : Facts σ) : σ 3=ev σ sol9 :=
  step f (path9 f (base σ)) mix9A (.lit 0) mix9C (useG1 f) (pad σ) test9

noncomputable def tab10 (d : Vec) : Vec := tab9 (updateR d 3 sol9)
theorem path10 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab10 d) :=
  path9 f (amend f u (take9 f))

end CommonTR
end QSR.Integration.Ord.AxisField.Lower
