import SolveCTR
import LineDTR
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

noncomputable def sol20 : Term55 := (.div (.mul (.neg (.lit 77241991)) (.mul (.atom 0) (.atom 1))) (.lit 25105379376))
noncomputable def mix20A : Term55 := (.div (.lit 13771521) (.lit 3352873216))
noncomputable def mix20C : Term55 := (.div (.mul (.lit 1530169) (.mul (.atom 0) (.atom 1))) (.lit 4184229896))

theorem test20 : linTest (tab20 PackT.Data.atom) (.sub (.atom 20) sol20)
    mix20A (.lit 0) mix20C lineV4 (.lit 0)=true := by decide +kernel

theorem take20 (f : Facts σ) : σ 20=ev σ sol20 :=
  step f (path20 f (base σ)) mix20A (.lit 0) mix20C (useV4 f) (pad σ) test20

noncomputable def tab21 (d : Vec) : Vec := tab20 (updateR d 20 sol20)
theorem path21 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab21 d) :=
  path20 f (amend f u (take20 f))

noncomputable def sol21 : Term55 := (.div (.add (.mul (.atom 0) (.add (.mul (.lit 49095304065168317199278257559864414861327208499138814637509808) (.mul (.atom 0) (.pow (.atom 2) 2))) (.add (.mul (.lit 195688581619036869650040557301913359314914772030860254979320) (.mul (.pow (.atom 1) 2) (.atom 2))) (.mul (.lit 6761086749982592315755699226184685319229252746005401447327306) (.atom 1))))) (.add (.mul (.neg (.lit 210936592558757029361248063612932084999879666821247733217791416)) (.atom 30)) (.mul (.neg (.lit 3662288655439836783898516181714483154469055323512687996050)) (.pow (.atom 1) 4)))) (.lit 27037361667088537439886417659145860991798612999918842842332963))
noncomputable def mix21A : Term55 := (.div (.lit 1) (.lit 4))
noncomputable def mix21C : Term55 := (.div (.mul (.atom 1) (.add (.mul (.neg (.lit 31959728752369374790469151593934308984685)) (.atom 0)) (.add (.mul (.mul (.neg (.lit 1811975844391285435751604404701429168752)) (.atom 0)) (.mul (.atom 1) (.atom 2))) (.mul (.lit 12413585004222891782410916495395408220) (.pow (.atom 1) 3))))) (.lit 4563782885602305349470325553162296352710662))

theorem test21 : linTest (tab21 PackT.Data.atom) (.sub (.atom 25) sol21)
    mix21A (.lit 0) mix21C lineU4 (.lit 0)=true := by decide +kernel

theorem take21 (f : Facts σ) : σ 25=ev σ sol21 :=
  step f (path21 f (base σ)) mix21A (.lit 0) mix21C (useU4 f) (pad σ) test21

noncomputable def tab22 (d : Vec) : Vec := tab21 (updateR d 25 sol21)
theorem path22 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab22 d) :=
  path21 f (amend f u (take21 f))

noncomputable def sol22 : Term55 := (.div (.add (.mul (.atom 0) (.add (.mul (.lit 415277798534697756106586682829287843294926984683190304817063935957267) (.atom 1)) (.add (.mul (.lit 14553235543053443755465412503514994853608739684134783379824079150920) (.mul (.atom 0) (.pow (.atom 2) 2))) (.mul (.lit 10389084958333185529461378059580497868315496733628374836401532469370) (.mul (.pow (.atom 1) 2) (.atom 2)))))) (.mul (.neg (.lit 37368664493737245220542843937214688553058784961652789891632531000)) (.pow (.atom 1) 4))) (.lit 11450692927052125338875351133228018234218467713391433197727807017560))
noncomputable def mix22A : Term55 := (.div (.lit 374400282759799611519) (.mul (.lit 588940499841715584180158464) (.atom 0)))
noncomputable def mix22B : Term55 := (.div (.mul (.lit 358982201241559444811373) (.atom 15)) (.mul (.lit 1295876406707718569081980036579328) (.pow (.atom 0) 2)))
noncomputable def mix22C : Term55 := (.div (.add (.mul (.atom 0) (.add (.mul (.atom 2) (.add (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.pow (.atom 15) 2) (.add (.mul (.pow (.atom 1) 2) (.add (.neg (.lit 68989906977150372179819984514820990295843686037892894882944333372302698720)) (.add (.mul (.lit 846108534043912236516358668784821239076550770665029164838383122571972000) (.pow (.atom 15) 2)) (.mul (.neg (.lit 200285360657018724996078909902618017496356907769524992752218802105600)) (.pow (.atom 15) 4))))) (.add (.mul (.neg (.lit 39612623430481360486823543213123405725490498164590825990130694699387977451040)) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.neg (.lit 326060149431211684325629636088069459796173997207914269761399292244149041600)) (.atom 0)) (.mul (.atom 2) (.pow (.atom 15) 2)))))) (.add (.mul (.lit 156231442821043135513104613622428399473800207763672263285456287805246953191360) (.mul (.atom 0) (.atom 2))) (.mul (.lit 1312508683478429858834984364083668109499787948524296828695954123419469230800) (.pow (.atom 1) 2))))) (.mul (.atom 0) (.add (.neg (.lit 5442855437887330194547456380434200570233424221712244954472053993373727607794200)) (.add (.mul (.neg (.lit 41771332430364170304665518271029345714909021068092540590683631288882316845116)) (.pow (.atom 15) 2)) (.mul (.neg (.lit 3157663537032940821548499181793096170545271883112769490203352592211589257680)) (.pow (.atom 15) 4))))))) (.add (.mul (.atom 15) (.add (.mul (.neg (.lit 940413427057723387066075813366443409188560844549431259296230080923033032158720)) (.atom 35)) (.add (.mul (.neg (.lit 1007585814704703628999366942892617938416315190588676349245960800988963963027200)) (.mul (.atom 15) (.atom 30))) (.mul (.mul (.neg (.lit 2119765871791890990925147690560354299768911948648963439577707485762992924006720)) (.pow (.atom 0) 2)) (.mul (.pow (.atom 2) 2) (.atom 15)))))) (.add (.mul (.lit 23444870805701170042233840114960600756335674337976704034641934695067620414592000) (.atom 30)) (.mul (.lit 25901497526020091010775831776986551433796313698422542796264103528508706478695040) (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 2))))))) (.mul (.pow (.atom 15) 2) (.add (.mul (.lit 467525735192137401249163562341766670881424760385724075551399597897592193388940) (.atom 0)) (.add (.mul (.lit 1299870880494169377238906984181530598280436975889790149255254595619706093860) (.pow (.atom 1) 3)) (.mul (.lit 278571506785868683500371374224348772624746444360333375294822895372848000) (.mul (.pow (.atom 1) 3) (.pow (.atom 15) 2)))))))) (.mul (.lit 3616966671798980188082963164655371706005177546648856145866687210214095643975) (.mul (.pow (.atom 1) 2) (.pow (.atom 15) 2))))) (.add (.mul (.neg (.lit 439978707973466539410627383159412253715206167661718059832996333386325350)) (.mul (.pow (.atom 1) 5) (.pow (.atom 15) 2))) (.mul (.lit 2155140947146422423098151207446014478418985397051695919490067169820000) (.mul (.pow (.atom 1) 5) (.pow (.atom 15) 4))))) (.mul (.lit 5462005810982746499231796776123117428371304879391884154329030910846818983008640) (.mul (.atom 0) (.pow (.atom 2) 2))))

theorem test22 : linTest (tab22 PackT.Data.atom) (.sub (.atom 30) sol22)
    mix22A mix22B mix22C lineR4 lineH4=true := by decide +kernel

theorem take22 (f : Facts σ) : σ 30=ev σ sol22 :=
  step f (path22 f (base σ)) mix22A mix22B mix22C (useR4 f) (useH4 f) test22

noncomputable def tab23 (d : Vec) : Vec := tab22 (updateR d 30 sol22)
theorem path23 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab23 d) :=
  path22 f (amend f u (take22 f))

noncomputable def sol23 : Term55 := (.div (.mul (.atom 15) (.add (.mul (.atom 0) (.add (.mul (.neg (.lit 8021869467241548716471818982611579474121994316228068424147888695380652)) (.atom 1)) (.add (.mul (.neg (.lit 275355358409425726231016624080077165005243800315385792890455070452330)) (.mul (.atom 0) (.pow (.atom 2) 2))) (.mul (.neg (.lit 201771985609377231899467729023676664608927796496493010916666234040080)) (.mul (.pow (.atom 1) 2) (.atom 2)))))) (.mul (.lit 708892525984870938461092357811609263440881066090065681942979350175) (.pow (.atom 1) 4)))) (.lit 435126331227980762877263343062664692900301773108874461513656666667280))
noncomputable def mix23A : Term55 := (.div (.mul (.neg (.lit 7302278299165666237755)) (.atom 15)) (.mul (.lit 22379738993985192198846021632) (.atom 0)))
noncomputable def mix23B : Term55 := (.div (.lit 23526731927178235250102187) (.mul (.lit 5183505626830874276327920146317312) (.pow (.atom 0) 2)))
noncomputable def mix23C : Term55 := (.div (.add (.mul (.atom 15) (.add (.mul (.atom 0) (.add (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.pow (.atom 1) 2) (.add (.mul (.lit 655529486030940769190115302992584798105046537891814451579097016842904101519200) (.pow (.atom 15) 2)) (.add (.lit 2892177744301047675558304767879817017108133440727157025834520199105838940605684800) (.mul (.neg (.lit 130351677602097437653673795294665253297272190602710603284475345440643052800)) (.pow (.atom 15) 4))))) (.add (.mul (.neg (.lit 850916905766464485306788747577501671319419860460740231038980975233648354774429861920)) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.neg (.lit 262880750393552765487112145416629646913437942287413749968715750556446242281908800)) (.atom 0)) (.mul (.atom 2) (.pow (.atom 15) 2)))))) (.add (.mul (.neg (.lit 32676006139612300719956143905214549957274724747772141059042483431310648649437969466788)) (.atom 0)) (.mul (.neg (.lit 2046080031894470531842967993473450782120547966628483056397846814764059251982380240)) (.mul (.atom 0) (.pow (.atom 15) 2)))))) (.add (.mul (.lit 924908435528933877614664052241310802447970102200454583793525122788875138772836380) (.pow (.atom 1) 2)) (.mul (.lit 198214407592778831301417908005616466839802421950605146012168461332497919184000) (.mul (.pow (.atom 1) 2) (.pow (.atom 15) 2)))))) (.add (.mul (.neg (.lit 3242945903556772187799060968585784140050398034190910058695866549025046127979354634560)) (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 3))) (.mul (.lit 332662653495001543373206065963396463059944359443468083956292698342415710297839316020) (.atom 0))))) (.mul (.lit 2573611760963588542043003812694863838102342817047238049475788034289996923746072425) (.pow (.atom 1) 2)))) (.add (.mul (.neg (.lit 313061877579006162125106109183774061221681719119487123989319385438384663389050)) (.pow (.atom 1) 5)) (.mul (.lit 1533466186281325347395544068007662784142962916186551866390070349132497060000) (.mul (.pow (.atom 1) 5) (.pow (.atom 15) 2)))))) (.mul (.mul (.neg (.lit 8510552215807451323018010805487308613537326126882706325585154858634653601323394560)) (.atom 35)) (.mul (.atom 0) (.pow (.atom 2) 2)))) (.mul (.lit 237203988359358714968638470393474743679309028302230745054201154396255654794099217920) (.mul (.atom 0) (.pow (.atom 2) 2))))

theorem test23 : linTest (tab23 PackT.Data.atom) (.sub (.atom 35) sol23)
    mix23A mix23B mix23C lineR4 lineH4=true := by decide +kernel

theorem take23 (f : Facts σ) : σ 35=ev σ sol23 :=
  step f (path23 f (base σ)) mix23A mix23B mix23C (useR4 f) (useH4 f) test23

noncomputable def tab24 (d : Vec) : Vec := tab23 (updateR d 35 sol23)
theorem path24 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab24 d) :=
  path23 f (amend f u (take23 f))

end CommonTR
end QSR.Integration.Ord.AxisField.Lower
