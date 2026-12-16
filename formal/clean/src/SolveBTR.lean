import SolveATR
import LineBTR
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

noncomputable def sol10 : Term55 := (.mul (.atom 0) (.atom 2))
noncomputable def mix10A : Term55 := (.div (.lit 13771521) (.lit 3352873216))

theorem test10 : linTest (tab10 PackT.Data.atom) (.sub (.atom 18) sol10)
    mix10A (.lit 0) (.lit 0) lineV2 (.lit 0)=true := by decide +kernel

theorem take10 (f : Facts σ) : σ 18=ev σ sol10 :=
  step f (path10 f (base σ)) mix10A (.lit 0) (.lit 0) (useV2 f) (pad σ) test10

noncomputable def tab11 (d : Vec) : Vec := tab10 (updateR d 18 sol10)
theorem path11 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab11 d) :=
  path10 f (amend f u (take10 f))

noncomputable def sol11 : Term55 := (.div (.add (.mul (.neg (.lit 32654742692018832)) (.atom 28)) (.add (.mul (.lit 4290293087080) (.pow (.atom 1) 2)) (.mul (.neg (.lit 32654742692018832)) (.mul (.atom 0) (.atom 2))))) (.lit 2092804471713213))
noncomputable def mix11A : Term55 := (.div (.lit 1) (.lit 2))
noncomputable def mix11C : Term55 := (.div (.mul (.neg (.lit 35813624)) (.pow (.atom 1) 2)) (.lit 563946233283))

theorem test11 : linTest (tab11 PackT.Data.atom) (.sub (.atom 23) sol11)
    mix11A (.lit 0) mix11C lineU2 (.lit 0)=true := by decide +kernel

theorem take11 (f : Facts σ) : σ 23=ev σ sol11 :=
  step f (path11 f (base σ)) mix11A (.lit 0) mix11C (useU2 f) (pad σ) test11

noncomputable def tab12 (d : Vec) : Vec := tab11 (updateR d 23 sol11)
theorem path12 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab12 d) :=
  path11 f (amend f u (take11 f))

noncomputable def sol12 : Term55 := (.div (.add (.mul (.atom 2) (.add (.mul (.neg (.lit 3132861804141847484256)) (.atom 0)) (.add (.mul (.mul (.neg (.lit 98016125792120597358)) (.atom 0)) (.mul (.atom 1) (.atom 2))) (.mul (.lit 196032251584241194716) (.mul (.atom 2) (.atom 6)))))) (.mul (.lit 62511045620447120035) (.pow (.atom 1) 2))) (.lit 16094401137983386169820))
noncomputable def mix12A : Term55 := (.div (.neg (.lit 118302538917908712408039)) (.mul (.lit 26949497414649806036696600412160) (.atom 0)))
noncomputable def mix12B : Term55 := (.div (.mul (.lit 1076946603724678334434119) (.atom 15)) (.mul (.lit 780241849148941184374439975132856320) (.pow (.atom 0) 2)))
noncomputable def mix12C : Term55 := (.div (.add (.mul (.atom 0) (.add (.mul (.atom 15) (.add (.mul (.atom 15) (.add (.add (.mul (.neg (.lit 42547731190041447)) (.pow (.atom 1) 2)) (.mul (.neg (.lit 172586608767282965400)) (.atom 28))) (.add (.mul (.neg (.lit 182941805293319943324)) (.mul (.atom 0) (.atom 2))) (.mul (.neg (.lit 2950185632386860)) (.mul (.pow (.atom 1) 2) (.pow (.atom 15) 2)))))) (.mul (.neg (.lit 34517321753456593080)) (.atom 33)))) (.add (.mul (.neg (.lit 2250957705640580506410)) (.atom 28)) (.add (.mul (.neg (.lit 4454177843679892053219)) (.mul (.atom 0) (.atom 2))) (.mul (.neg (.lit 9238961760932995514)) (.pow (.atom 1) 2)))))) (.mul (.mul (.neg (.lit 221580269277342390)) (.atom 1)) (.mul (.atom 6) (.pow (.atom 15) 2)))) (.mul (.lit 112660807965883703188740) (.atom 0)))

theorem test12 : linTest (tab12 PackT.Data.atom) (.sub (.atom 28) sol12)
    mix12A mix12B mix12C lineR2 lineH2=true := by decide +kernel

theorem take12 (f : Facts σ) : σ 28=ev σ sol12 :=
  step f (path12 f (base σ)) mix12A mix12B mix12C (useR2 f) (useH2 f) test12

noncomputable def tab13 (d : Vec) : Vec := tab12 (updateR d 28 sol12)
theorem path13 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab13 d) :=
  path12 f (amend f u (take12 f))

noncomputable def sol13 : Term55 := (.div (.mul (.atom 15) (.add (.mul (.atom 2) (.add (.mul (.neg (.lit 1099969759497007424322)) (.atom 0)) (.add (.mul (.mul (.lit 79419249829015872534) (.atom 0)) (.mul (.atom 1) (.atom 2))) (.mul (.neg (.lit 158838499658031745068)) (.mul (.atom 2) (.atom 6)))))) (.mul (.lit 49094141301144557975) (.pow (.atom 1) 2)))) (.lit 9656640682790031701892))
noncomputable def mix13A : Term55 := (.div (.mul (.lit 31952221527489232695849) (.atom 15)) (.mul (.lit 5389899482929961207339320082432) (.atom 0)))
noncomputable def mix13B : Term55 := (.div (.neg (.lit 1734548598885045110458833)) (.mul (.lit 16426144192609288092093473160691712) (.pow (.atom 0) 2)))
noncomputable def mix13C : Term55 := (.div (.add (.mul (.atom 0) (.add (.mul (.atom 15) (.add (.mul (.atom 2) (.add (.mul (.lit 4849726201932124670653052312943) (.atom 0)) (.add (.mul (.mul (.neg (.lit 31205089742718996803885693661)) (.atom 0)) (.mul (.atom 1) (.atom 2))) (.mul (.lit 62410179485437993607771387322) (.mul (.atom 2) (.atom 6)))))) (.add (.mul (.lit 19823188652162948978531428564) (.pow (.atom 1) 2)) (.mul (.lit 79127269979125447408711910) (.mul (.pow (.atom 1) 2) (.pow (.atom 15) 2)))))) (.mul (.lit 1115168751217678877340880511604) (.atom 33)))) (.mul (.mul (.lit 4837869154139327803090044495) (.atom 1)) (.mul (.atom 6) (.atom 15)))) (.mul (.lit 32152147295615336467352739275796) (.atom 0)))

theorem test13 : linTest (tab13 PackT.Data.atom) (.sub (.atom 33) sol13)
    mix13A mix13B mix13C lineR2 lineH2=true := by decide +kernel

theorem take13 (f : Facts σ) : σ 33=ev σ sol13 :=
  step f (path13 f (base σ)) mix13A mix13B mix13C (useR2 f) (useH2 f) test13

noncomputable def tab14 (d : Vec) : Vec := tab13 (updateR d 33 sol13)
theorem path14 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab14 d) :=
  path13 f (amend f u (take13 f))

noncomputable def sol14 : Term55 := (.div (.add (.mul (.neg (.lit 308673102264087448751771717172)) (.mul (.atom 0) (.atom 2))) (.add (.mul (.neg (.lit 2388018967364812285990000105)) (.pow (.atom 1) 2)) (.mul (.mul (.lit 10803570915046533546904362414) (.atom 0)) (.mul (.atom 1) (.pow (.atom 2) 2))))) (.mul (.lit 21607141830093067093808724828) (.pow (.atom 2) 2)))
noncomputable def mix14A : Term55 := (.div (.neg (.lit 78364062159822895)) (.mul (.lit 82825669699974400224256) (.mul (.pow (.atom 0) 3) (.pow (.atom 2) 2))))
noncomputable def mix14C : Term55 := (.div (.add (.mul (.atom 0) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.atom 0) (.add (.add (.neg (.lit 1637984836646051267494912214969031399606)) (.mul (.lit 19963105273862608151957099697951684840) (.mul (.atom 1) (.atom 2)))) (.add (.mul (.lit 785641543980540322419371361412346004) (.pow (.atom 15) 2)) (.mul (.lit 5503464192579693090058946850292080) (.mul (.pow (.atom 1) 2) (.pow (.atom 2) 2)))))) (.add (.mul (.neg (.lit 53414748649013683762526935413543526080)) (.mul (.atom 2) (.atom 6))) (.add (.mul (.lit 88052606148433883010609988843419240) (.pow (.atom 1) 3)) (.mul (.mul (.neg (.lit 25682832898705234420275085301363040)) (.atom 1)) (.mul (.pow (.atom 2) 2) (.atom 6))))))) (.add (.mul (.lit 437517359904251450388244919492158209612) (.atom 6)) (.mul (.neg (.lit 1571283087961080644838742722824692008)) (.mul (.atom 6) (.pow (.atom 15) 2)))))) (.add (.mul (.neg (.lit 25890303430787160894933893744853205949682)) (.atom 0)) (.add (.mul (.lit 163657891008188084125088672254809322248) (.mul (.atom 0) (.pow (.atom 15) 2))) (.mul (.neg (.lit 7030047163185293852856343205669505180)) (.pow (.atom 1) 3)))))) (.mul (.atom 6) (.add (.mul (.atom 2) (.add (.mul (.lit 26977076202576934917225472035280312800) (.mul (.atom 2) (.atom 6))) (.add (.mul (.neg (.lit 234806949729157021361626636915784640)) (.pow (.atom 1) 3)) (.mul (.mul (.lit 36689761283864620600392979001947200) (.atom 1)) (.mul (.pow (.atom 2) 2) (.atom 6)))))) (.mul (.lit 1809970237495585372995871992892506600) (.pow (.atom 1) 2)))))) (.mul (.pow (.atom 1) 2) (.mul (.atom 0) (.add (.neg (.lit 105652798691003781787273402565287599455)) (.add (.mul (.lit 1160334086102448158938741952378675165) (.pow (.atom 15) 2)) (.mul (.neg (.lit 69532106109398035957734969264000)) (.pow (.atom 15) 4)))))))) (.add (.mul (.mul (.lit 117403474864578510680813318457892320) (.pow (.atom 1) 2)) (.mul (.pow (.atom 6) 2) (.pow (.atom 2) 2))) (.mul (.neg (.lit 14675904513545848240157191600778880)) (.mul (.pow (.atom 2) 4) (.pow (.atom 6) 3))))) (.mul (.lit 90409248812587563796248302930955057888) (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 2))))

theorem test14 : linTest (tab14 PackT.Data.atom) (.sub (.atom 6) sol14)
    mix14A (.lit 0) mix14C lineF2 (.lit 0)=true := by decide +kernel

theorem take14 (f : Facts σ) : σ 6=ev σ sol14 :=
  step f (path14 f (base σ)) mix14A (.lit 0) mix14C (useF2 f) (pad σ) test14

noncomputable def tab15 (d : Vec) : Vec := tab14 (updateR d 6 sol14)
theorem path15 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab15 d) :=
  path14 f (amend f u (take14 f))

noncomputable def sol15 : Term55 := (.div (.add (.mul (.atom 0) (.mul (.atom 2) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.neg (.lit 13728769953928045809294639593366537898438761906205717009307506)) (.add (.mul (.lit 244016643469035960083970832780984628382862703860434750395904) (.atom 7)) (.mul (.lit 1852002300261103695343550235831974769031188663922137164916864) (.mul (.atom 1) (.atom 2)))))) (.mul (.lit 244016643469035960083970832780984628382862703860434750395904) (.mul (.atom 2) (.atom 9))))) (.mul (.neg (.lit 1367256901915899188085368301153653593650982157687972590283016)) (.pow (.atom 1) 2))))) (.mul (.neg (.lit 1397145474181055579423593386287542010738216614185502701125)) (.pow (.atom 1) 4))) (.mul (.lit 7819371407101344016575847613724733661999201212576621293168) (.mul (.atom 0) (.atom 2))))
noncomputable def mix15A : Term55 := (.div (.neg (.lit 4590507)) (.mul (.lit 53645971456) (.pow (.atom 0) 4)))
noncomputable def mix15C : Term55 := (.div (.add (.mul (.atom 0) (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.add (.neg (.lit 3907167659857647982593021658802277100823975096282877509268)) (.mul (.lit 86472639132431336071753559354543971429279250480292884976) (.mul (.atom 1) (.atom 2)))) (.add (.mul (.lit 288846043230729468460640096568242525814574882482492878085) (.pow (.atom 15) 2)) (.mul (.neg (.lit 105703585058137490787115474024127712014401758895309866)) (.pow (.atom 15) 4))))) (.mul (.lit 19915682725037074646368550560014165339954926368969662621936) (.mul (.atom 0) (.pow (.atom 2) 2))))) (.add (.mul (.neg (.lit 2765025183929776028537500173632151012914300329921025764825686)) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.lit 11128099093209898094964613750244617948036152350844265856442) (.atom 0)) (.mul (.atom 2) (.pow (.atom 15) 2))))))) (.mul (.lit 4778473340669724739541643205309924373955397364106731330) (.pow (.atom 1) 4))) (.mul (.lit 2178720030973535357892596721258791324846988427325310271392) (.mul (.atom 0) (.atom 2))))

theorem test15 : linTest (tab15 PackT.Data.atom) (.sub (.atom 14) sol15)
    mix15A (.lit 0) mix15C lineG2 (.lit 0)=true := by decide +kernel

theorem take15 (f : Facts σ) : σ 14=ev σ sol15 :=
  step f (path15 f (base σ)) mix15A (.lit 0) mix15C (useG2 f) (pad σ) test15

noncomputable def tab16 (d : Vec) : Vec := tab15 (updateR d 14 sol15)
theorem path16 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab16 d) :=
  path15 f (amend f u (take15 f))

end CommonTR
end QSR.Integration.Ord.AxisField.Lower
