import SolveBTR
import LineCTR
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

noncomputable def sol16 : Term55 := (.div (.mul (.neg (.lit 3711)) (.mul (.atom 0) (.atom 15))) (.lit 28952))
noncomputable def mix16A : Term55 := (.div (.lit 13771521) (.lit 3352873216))

theorem test16 : linTest (tab16 PackT.Data.atom) (.sub (.atom 19) sol16)
    mix16A (.lit 0) (.lit 0) lineV3 (.lit 0)=true := by decide +kernel

theorem take16 (f : Facts σ) : σ 19=ev σ sol16 :=
  step f (path16 f (base σ)) mix16A (.lit 0) (.lit 0) (useV3 f) (pad σ) test16

noncomputable def tab17 (d : Vec) : Vec := tab16 (updateR d 19 sol16)
theorem path17 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab17 d) :=
  path16 f (amend f u (take16 f))

noncomputable def sol17 : Term55 := (.div (.add (.mul (.atom 15) (.add (.mul (.mul (.neg (.lit 223025688595066904234485544211696)) (.atom 0)) (.mul (.atom 1) (.atom 2))) (.add (.mul (.neg (.lit 1866532550888767517201561578400)) (.pow (.atom 1) 3)) (.mul (.lit 22414791423162118347013736080260252) (.atom 0))))) (.mul (.neg (.lit 174872821687790258793517026945754464)) (.atom 29))) (.lit 16811093567371588760260302060195189))
noncomputable def mix17A : Term55 := (.div (.lit 1) (.lit 3))

theorem test17 : linTest (tab17 PackT.Data.atom) (.sub (.atom 24) sol17)
    mix17A (.lit 0) (.lit 0) lineU3 (.lit 0)=true := by decide +kernel

theorem take17 (f : Facts σ) : σ 24=ev σ sol17 :=
  step f (path17 f (base σ)) mix17A (.lit 0) (.lit 0) (useU3 f) (pad σ) test17

noncomputable def tab18 (d : Vec) : Vec := tab17 (updateR d 24 sol17)
theorem path18 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab18 d) :=
  path17 f (amend f u (take17 f))

noncomputable def sol18 : Term55 := (.div (.mul (.atom 15) (.add (.mul (.lit 21405182519980764948917681128588496374395) (.atom 0)) (.add (.mul (.mul (.lit 884395299859356274175258074038156865668) (.atom 0)) (.mul (.atom 1) (.atom 2))) (.mul (.neg (.lit 6387504117457705973726482534643262310)) (.pow (.atom 1) 3))))) (.lit 67722473036565470152188958474201494009888))
noncomputable def mix18A : Term55 := (.div (.neg (.lit 26593263946838209696857)) (.mul (.lit 1680591106583414712268195102720) (.atom 0)))
noncomputable def mix18B : Term55 := (.div (.mul (.neg (.lit 358982201241559444811373)) (.atom 15)) (.mul (.lit 97312947435606045499177569227898880) (.pow (.atom 0) 2)))
noncomputable def mix18C : Term55 := (.div (.add (.mul (.atom 15) (.add (.mul (.atom 0) (.mul (.atom 2) (.add (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.pow (.atom 1) 2) (.add (.neg (.lit 9118247054672307723161527235293262425015190107847370631821504)) (.add (.mul (.lit 2788695915810788600886320762645446858000718192899512788338062) (.pow (.atom 15) 2)) (.mul (.lit 2516277980041438516705240507647650652717241605422007605520) (.pow (.atom 15) 4))))) (.add (.mul (.neg (.lit 1907260668504863277532806506546006998129735914381074928953092746)) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.lit 442732766299754194493176559699119996450251336089758599149222124) (.atom 0)) (.mul (.atom 2) (.pow (.atom 15) 2)))))) (.add (.add (.mul (.neg (.lit 95703944708770703332910574575337708188269310531977590546630312411)) (.atom 0)) (.mul (.lit 12501786941530288593941838121394412985311717880694785097496094680) (.atom 34))) (.add (.mul (.lit 30559923634851816562968937630075231741873088152809474682768231440) (.mul (.atom 15) (.atom 29))) (.mul (.neg (.lit 3810269912945582269516320696116890274299699887102516949248147729)) (.mul (.atom 0) (.pow (.atom 15) 2))))))) (.add (.mul (.neg (.lit 2616683920442206306862886005789785491005847321337582305631017249)) (.pow (.atom 1) 2)) (.mul (.neg (.lit 3634431766698639101547047916342192906013465218579493145615700)) (.mul (.pow (.atom 1) 2) (.pow (.atom 15) 2))))))) (.add (.mul (.neg (.lit 28117422382479235803971317628342762812338266209086809828625)) (.mul (.pow (.atom 1) 4) (.pow (.atom 15) 2))) (.mul (.neg (.lit 6980976304081439395372434307662393679942078392405801852508135)) (.pow (.atom 1) 4))))) (.mul (.mul (.neg (.lit 994691414108121847266172854963207632354142500690786291432133661920)) (.atom 29)) (.mul (.atom 0) (.pow (.atom 2) 2)))) (.mul (.lit 10178393712935222523444756562869349541527526856347940620202495126720) (.mul (.atom 0) (.pow (.atom 2) 2))))

theorem test18 : linTest (tab18 PackT.Data.atom) (.sub (.atom 29) sol18)
    mix18A mix18B mix18C lineR3 lineH3=true := by decide +kernel

theorem take18 (f : Facts σ) : σ 29=ev σ sol18 :=
  step f (path18 f (base σ)) mix18A mix18B mix18C (useR3 f) (useH3 f) test18

noncomputable def tab19 (d : Vec) : Vec := tab18 (updateR d 29 sol18)
theorem path19 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab19 d) :=
  path18 f (amend f u (take18 f))

noncomputable def sol19 : Term55 := (.div (.add (.mul (.lit 83977353413575429063636088982808530014398131) (.atom 0)) (.add (.mul (.mul (.lit 2196110275768102132245644391656163184906860) (.atom 0)) (.mul (.atom 1) (.atom 2))) (.mul (.neg (.lit 11751828234759355977228553961477803537250)) (.pow (.atom 1) 3)))) (.lit 3047511286645446156848503131339067230444960))
noncomputable def mix19A : Term55 := (.div (.mul (.lit 24947185198964100815133) (.atom 15)) (.mul (.lit 1680591106583414712268195102720) (.atom 0)))
noncomputable def mix19B : Term55 := (.div (.neg (.lit 20439285078271443114946437)) (.mul (.lit 97312947435606045499177569227898880) (.pow (.atom 0) 2)))
noncomputable def mix19C : Term55 := (.div (.add (.mul (.atom 0) (.mul (.atom 2) (.add (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.pow (.atom 1) 2) (.add (.mul (.neg (.lit 69641832816399548741719854928275777837840586581583688162129598160506)) (.pow (.atom 15) 2)) (.add (.lit 13126724889569256915251051918528054867336109547890798966341703265585368) (.mul (.lit 704461982395785672988521353130976736958491857873146128519163523680) (.pow (.atom 15) 4))))) (.add (.mul (.lit 2150682780665684123762103620167755608798258766793805219515176264634468704) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.lit 303355503295793890412592485957648065811669069020063999736435197161791604) (.atom 0)) (.mul (.atom 2) (.pow (.atom 15) 2)))))) (.add (.mul (.lit 1643136754725329240164601323339123893175566305033854161653863168879915200) (.atom 34)) (.add (.mul (.lit 1663494324528324687688495112283425441901611367959330393834799357112123305) (.mul (.atom 0) (.pow (.atom 15) 2))) (.mul (.neg (.lit 55600906434491350049223185754297303474524515383580060562856142519339595874)) (.atom 0)))))) (.add (.mul (.neg (.lit 692366087487717456355232353872333447684243056243851287846593259216072324)) (.pow (.atom 1) 2)) (.mul (.neg (.lit 961658870179841156386238522124067815085873967253481145610694267813200)) (.mul (.pow (.atom 1) 2) (.pow (.atom 15) 2))))))) (.add (.mul (.neg (.lit 7439778864046677231328624446723735088176486859332410637640925650500)) (.mul (.pow (.atom 1) 4) (.pow (.atom 15) 2))) (.mul (.neg (.lit 1847143712215923171255779342627397389014661212070772305772848268879260)) (.pow (.atom 1) 4)))) (.mul (.lit 47301071976327417851842566477992692666784888916927575041967516162873690880) (.mul (.atom 0) (.pow (.atom 2) 2))))

theorem test19 : linTest (tab19 PackT.Data.atom) (.sub (.atom 34) sol19)
    mix19A mix19B mix19C lineR3 lineH3=true := by decide +kernel

theorem take19 (f : Facts σ) : σ 34=ev σ sol19 :=
  step f (path19 f (base σ)) mix19A mix19B mix19C (useR3 f) (useH3 f) test19

noncomputable def tab20 (d : Vec) : Vec := tab19 (updateR d 34 sol19)
theorem path20 (f : Facts σ) {d : Vec} (u : Input σ d) : Input σ (tab20 d) :=
  path19 f (amend f u (take19 f))

noncomputable def lineF3r : Term55 := (.div (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.mul (.atom 0) (.add (.mul (.lit 8395154715293261432362608247022186880) (.mul (.atom 13) (.atom 2))) (.add (.mul (.mul (.neg (.lit 3009121157521873032955085515386453120)) (.atom 0)) (.mul (.atom 1) (.mul (.atom 8) (.atom 2)))) (.mul (.lit 10009108095559842994212650126231393280) (.mul (.atom 0) (.atom 8)))))) (.mul (.neg (.lit 38717238080161785370230190502377600)) (.mul (.pow (.atom 1) 2) (.atom 13))))) (.mul (.lit 3892435370536872310666356807592704) (.mul (.atom 16) (.atom 2))))) (.mul (.mul (.lit 77434476160323570740460381004755200) (.pow (.atom 0) 2)) (.mul (.pow (.atom 1) 2) (.atom 8)))) (.mul (.lit 15987707256775473105351161828499) (.pow (.atom 2) 2)))
noncomputable def lineF3i : Term55 := (.div (.mul (.pow (.atom 0) 3) (.add (.mul (.neg (.lit 329320158947967912431994637416722589586609546098432)) (.atom 0)) (.add (.mul (.neg (.lit 18667267266514687548242568126627916740430236800)) (.pow (.atom 1) 3)) (.mul (.mul (.neg (.lit 8352010443573999402510203119951254828324980997120)) (.atom 0)) (.mul (.atom 1) (.atom 2)))))) (.lit 4474079029250498622604000863477066605399295))
noncomputable def mixF3C : Term55 := (.div (.mul (.atom 0) (.add (.mul (.atom 15) (.add (.mul (.atom 0) (.add (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.atom 2) (.add (.mul (.atom 0) (.add (.add (.neg (.lit 1041764598696423487441155306659860224765325145533624661845637679887880167274668498311579171088700)) (.mul (.neg (.lit 102679206989990539736229516828503661059231444863245260445083361928143485661680670225862408267200)) (.mul (.atom 1) (.atom 2)))) (.add (.mul (.lit 9193672380894027131295574704103390286323648372345505640193548106803783481336617180829146454560) (.pow (.atom 15) 2)) (.mul (.mul (.neg (.lit 47226173349079956230332299903745436175327954058336667607774389778510153089397179750964672000)) (.atom 1)) (.mul (.atom 2) (.pow (.atom 15) 2)))))) (.add (.mul (.neg (.lit 42122029516633784878803879171825574838167467509443106386848779350242736914315223801424337600)) (.pow (.atom 1) 3)) (.mul (.lit 137769134242474044007295545436356749599745409604846769943406603615364760840020786950592000) (.mul (.pow (.atom 1) 3) (.pow (.atom 15) 2)))))) (.add (.mul (.neg (.lit 13498006427390497757181150322574246649396381524762249886712027377888606481288117166836444894800)) (.pow (.atom 1) 2)) (.mul (.lit 1812315664257864143526347409739610325104459507536466824921014393810436179011433355319856000) (.mul (.pow (.atom 1) 2) (.pow (.atom 15) 2)))))) (.add (.mul (.lit 40147232436963625181878639367809817325203916567743512320923992436699790005830639486380196470940800) (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 3))) (.mul (.lit 28234665727413888635716894873430790721971328875903598550758893113672032060827912839949199546282200) (.atom 0))))) (.add (.mul (.neg (.lit 1017203701789155147890161290261171521594700894535856648443450794342828522105767708344677629072799240)) (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 2))) (.mul (.mul (.neg (.lit 7277975526246298990716717552574336065657109593372734845727301479778492539272467517079726157862080)) (.pow (.atom 0) 2)) (.mul (.pow (.atom 2) 2) (.pow (.atom 15) 2)))))) (.add (.mul (.neg (.lit 36877080641635474823114528564022097458617815080236406913181483144657687907894518426941620664321215666)) (.mul (.pow (.atom 0) 2) (.atom 2))) (.mul (.mul (.lit 51245607498813980973608870705207140393083505853566995695784106235628401534686908663141435945805680) (.pow (.atom 0) 2)) (.mul (.pow (.atom 15) 2) (.atom 2)))))) (.mul (.lit 237214474102736399725850712163587776635483519201440675282007010374799167162100557804752487989000) (.pow (.atom 1) 4)))) (.add (.mul (.neg (.lit 4655322125461731967588177334023818306264469922987277022603443960460933212036184901815666000)) (.pow (.atom 1) 7)) (.mul (.lit 15226229747344607768709466981925294985790040372860148172076177082971128127088347512720000) (.mul (.pow (.atom 1) 7) (.pow (.atom 15) 2)))))) (.mul (.mul (.neg (.lit 6880015769030497072400999364765975891040005297401230535181971443303521571332277868457554306284800)) (.atom 0)) (.mul (.atom 13) (.pow (.atom 2) 2))))) (.mul (.lit 612405843169349618805842156429572523574687309518435842948392934524274099064689523700290903685) (.pow (.atom 2) 2)))

theorem testF3 : linTest (tab20 PackT.Data.atom) (.add lineF3r (.mul (.atom 15) lineF3i))
    (.lit 1) (.lit 0) mixF3C lineF3 (.lit 0)=true := by decide +kernel

theorem splitF3 (f : Facts σ) : ev σ lineF3r=0 ∧ ev σ lineF3i=0 :=
  splitStep f (path20 f (base σ)) mixF3C (useF3 f) (by decide) (by decide) testF3

theorem useF3r (f : Facts σ) : ev σ lineF3r=0 := (splitF3 f).1
theorem useF3i (f : Facts σ) : ev σ lineF3i=0 := (splitF3 f).2

end CommonTR
end QSR.Integration.Ord.AxisField.Lower
