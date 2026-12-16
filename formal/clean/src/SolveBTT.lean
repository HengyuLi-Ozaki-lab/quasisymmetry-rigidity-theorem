import SolveATT
import LineBTT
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
namespace CommonTT
open FaceZ





open Series0ax Labels0au
variable {F : Type} [Field F] [CharZero F]
variable {σ : ℕ→F} {d0 : Vec}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000000
set_option maxRecDepth 360000

noncomputable def lineB2 : Term55 :=
  .add lineJ2 (.mul (.add (.mul (.lit 9) (.atom 1)) (.lit 12)) lineR2)
theorem useB2 (f : Facts σ) : ev σ lineB2 = 0 := by
  change ev σ lineJ2 + ev σ (.add (.mul (.lit 9) (.atom 1)) (.lit 12)) * ev σ lineR2=0
  rw [useR2 f,useJ2 f,mul_zero,add_zero]

noncomputable def sol0_3 : Term55 := (.div (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.neg (.lit 37861898518224)) (.add (.mul (.neg (.lit 5213376688608)) (.atom 11)) (.mul (.neg (.lit 808972244784)) (.atom 3))))) (.add (.mul (.atom 24) (.add (.neg (.lit 17326823726592)) (.add (.mul (.neg (.lit 546938738100)) (.atom 24)) (.mul (.neg (.lit 89885804976)) (.atom 3))))) (.add (.mul (.neg (.lit 4912092786744)) (.atom 3)) (.neg (.lit 130844746236204)))))) (.add (.mul (.atom 24) (.add (.add (.neg (.lit 57990136250880)) (.mul (.lit 1453682407590) (.atom 24))) (.add (.mul (.neg (.lit 2217334512312)) (.atom 3)) (.mul (.lit 17265455208) (.mul (.atom 3) (.atom 24)))))) (.add (.neg (.lit 178162192961280)) (.add (.mul (.neg (.lit 9881304365196)) (.atom 3)) (.mul (.neg (.lit 157300158708)) (.pow (.atom 3) 2))))))) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.lit 37259436672) (.add (.mul (.lit 14047711902) (.atom 24)) (.mul (.lit 1918383912) (.atom 3))))) (.add (.lit 9265558447456) (.mul (.lit 911980633689) (.atom 3))))) (.add (.neg (.lit 36702625167360)) (.add (.mul (.neg (.lit 791412560640)) (.atom 3)) (.mul (.lit 112357256220) (.pow (.atom 3) 2)))))) (.add (.neg (.lit 54702371046400)) (.add (.mul (.lit 289840107249) (.pow (.atom 3) 2)) (.mul (.lit 1017089187840) (.atom 3)))))) (.lit 1173509120520))
theorem pivot0_3 : testT tab0_3 (.sub (.atom 13) sol0_3) (.div (.lit 3) (.lit 1880)) lineB2=true := by
  decide +kernel
theorem take0_3 (f : Facts σ) (g : Marks0 σ) : σ 13=ev σ sol0_3 :=
  step f (path0_3 f g) (.div (.lit 3) (.lit 1880)) (useB2 f) pivot0_3

noncomputable def tab0_4 : Vec := update tab0_3 13 sol0_3
theorem path0_4 (f : Facts σ) (g : Marks0 σ) : Input σ tab0_4 :=
  amend f (path0_3 f g) (take0_3 f g)

noncomputable def sol0_4 : Term55 := (.div (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.neg (.lit 120077008694558784)) (.add (.mul (.neg (.lit 17439464109833568)) (.atom 11)) (.mul (.neg (.lit 542820376250064)) (.atom 3))))) (.add (.mul (.atom 24) (.add (.neg (.lit 47326010845588992)) (.add (.mul (.neg (.lit 9946279563660)) (.atom 24)) (.mul (.neg (.lit 60313375138896)) (.atom 3))))) (.add (.neg (.lit 377339120511934284)) (.mul (.neg (.lit 5503384915603344)) (.atom 3)))))) (.add (.mul (.atom 3) (.add (.add (.neg (.lit 6174251350871076)) (.mul (.neg (.lit 93702622583592)) (.atom 24))) (.add (.mul (.neg (.lit 105548406493068)) (.atom 3)) (.mul (.lit 11585120444568) (.pow (.atom 24) 2))))) (.add (.neg (.lit 473761657578084480)) (.add (.mul (.neg (.lit 137944038250782720)) (.atom 24)) (.mul (.lit 13663140726750570) (.pow (.atom 24) 2))))))) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.lit 32125154608512) (.add (.mul (.lit 8155962025362) (.atom 24)) (.mul (.lit 1287235604952) (.atom 3))))) (.add (.lit 27304662682923776) (.mul (.lit 599541449174019) (.atom 3))))) (.add (.neg (.lit 86931183779573760)) (.add (.mul (.lit 1982184074956800) (.atom 3)) (.mul (.lit 75391718923620) (.pow (.atom 3) 2)))))) (.add (.neg (.lit 136306721072614400)) (.add (.mul (.lit 223527062696949) (.pow (.atom 3) 2)) (.mul (.lit 9422067361861440) (.atom 3)))))) (.lit 232354805862960))
theorem pivot0_4 : testT tab0_4 (.sub (.atom 17) sol0_4) (.div (.neg (.lit 1)) (.lit 4)) lineR2=true := by
  decide +kernel
theorem take0_4 (f : Facts σ) (g : Marks0 σ) : σ 17=ev σ sol0_4 :=
  step f (path0_4 f g) (.div (.neg (.lit 1)) (.lit 4)) (useR2 f) pivot0_4

noncomputable def tab0_5 : Vec := update tab0_4 17 sol0_4
theorem path0_5 (f : Facts σ) (g : Marks0 σ) : Input σ tab0_5 :=
  amend f (path0_4 f g) (take0_4 f g)

noncomputable def sol0_5 : Term55 := (.div (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.add (.lit 28257043663659365280) (.mul (.lit 3305509130522111040) (.atom 11))) (.add (.mul (.lit 45650303773161120) (.atom 3)) (.mul (.lit 173417762169856512) (.atom 24))))) (.add (.mul (.atom 24) (.add (.lit 10068496008152921856) (.add (.mul (.neg (.lit 89104917212700840)) (.atom 24)) (.mul (.lit 31981908725290656) (.atom 3))))) (.add (.lit 110117794087554576840) (.mul (.lit 832957372983795840) (.atom 3)))))) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.neg (.lit 2489301767284622532)) (.add (.mul (.lit 2015671779334224) (.atom 3)) (.mul (.lit 18193370184158400) (.atom 24))))) (.add (.lit 44588129144523852096) (.mul (.neg (.lit 351363611651184)) (.atom 3))))) (.add (.lit 211950974425445640000) (.add (.mul (.lit 1705216764891206160) (.atom 3)) (.mul (.lit 8876447955892440) (.pow (.atom 3) 2))))))) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.neg (.lit 190424496021109920)) (.add (.mul (.lit 396056907953820) (.atom 24)) (.mul (.neg (.lit 682572506193072)) (.atom 3))))) (.add (.neg (.lit 8062964396526412710)) (.mul (.lit 12575191685512698) (.atom 3))))) (.add (.lit 67935952799114526720) (.add (.mul (.neg (.lit 375984299259188136)) (.atom 3)) (.mul (.neg (.lit 1107887489231688)) (.pow (.atom 3) 2)))))) (.add (.lit 184359307725800064000) (.add (.mul (.neg (.lit 932273288875051200)) (.atom 3)) (.mul (.lit 394879576985190) (.pow (.atom 3) 2))))))) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.lit 42344788419269352) (.add (.mul (.neg (.lit 467283088708128)) (.atom 24)) (.mul (.neg (.lit 63813122448768)) (.atom 3))))) (.add (.neg (.lit 573619261924577664)) (.mul (.neg (.lit 25242047159106096)) (.atom 3))))) (.add (.neg (.lit 8022465762264265760)) (.add (.mul (.neg (.lit 78696469145146545)) (.atom 3)) (.mul (.neg (.lit 3737451770902080)) (.pow (.atom 3) 2)))))) (.add (.lit 31290835335963033600) (.add (.mul (.neg (.lit 983693595369893760)) (.atom 3)) (.mul (.neg (.lit 23398376136363756)) (.pow (.atom 3) 2)))))) (.add (.lit 46096684820172800000) (.add (.mul (.neg (.lit 41857738687393200)) (.pow (.atom 3) 2)) (.mul (.neg (.lit 3586379064067008000)) (.atom 3)))))) (.lit 12547159516599840))
theorem pivot0_5 : testT tab0_5 (.sub (.atom 21) sol0_5) (.div (.lit 1) (.lit 4)) lineH2=true := by
  decide +kernel
theorem take0_5 (f : Facts σ) (g : Marks0 σ) : σ 21=ev σ sol0_5 :=
  step f (path0_5 f g) (.div (.lit 1) (.lit 4)) (useH2 f) pivot0_5

noncomputable def tab0_6 : Vec := update tab0_5 21 sol0_5
theorem path0_6 (f : Facts σ) (g : Marks0 σ) : Input σ tab0_6 :=
  amend f (path0_5 f g) (take0_5 f g)

noncomputable def result0B : Term55 := (.add (.add (.add (.add (.add (.add (.sub (.sub (.sub (.add (.mul (.mul (.neg (.lit 8949204)) (.atom 3)) (.atom 24)) (.mul (.mul (.lit 17898408) (.atom 3)) (.atom 11))) (.mul (.lit 26516160) (.atom 3))) (.mul (.mul (.lit 1527984) (.pow (.atom 24) 2)) (.atom 11))) (.mul (.lit 75181095) (.pow (.atom 24) 2))) (.mul (.mul (.lit 227021184) (.atom 24)) (.atom 11))) (.mul (.lit 222168320) (.atom 24))) (.mul (.lit 71593632) (.pow (.atom 11) 3))) (.mul (.lit 314216496) (.pow (.atom 11) 2))) (.mul (.lit 891728640) (.atom 11))) (.lit 305536000))
theorem finish0B : testT tab0_6 result0B (.lit 4474602) lineW2=true := by
  decide +kernel
theorem get0B (f : Facts σ) (g : Marks0 σ) :
    SlowUa.row0B (σ 3) (σ 11) (σ 24)=0 := by
  have p := lin f (path0_6 f g) (.lit 4474602) (useW2 f) finish0B
  change (((((((((((((-((8949204:ℕ):F))*(σ 3))*(σ 24))+((((17898408:ℕ):F)*(σ 3))*(σ 11)))-(((26516160:ℕ):F)*(σ 3)))-((((1527984:ℕ):F)*((σ 24)^2))*(σ 11)))-(((75181095:ℕ):F)*((σ 24)^2)))+((((227021184:ℕ):F)*(σ 24))*(σ 11)))+(((222168320:ℕ):F)*(σ 24)))+(((71593632:ℕ):F)*((σ 11)^3)))+(((314216496:ℕ):F)*((σ 11)^2)))+(((891728640:ℕ):F)*(σ 11)))+((305536000:ℕ):F))=0 at p
  simpa only [SlowUa.row0B,Nat.cast_ofNat] using p

noncomputable def sol1_3 : Term55 := (.div (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.neg (.lit 52321658222427227665695610457928703248428928)) (.add (.mul (.neg (.lit 707230711099972501228553028999795961410816)) (.atom 11)) (.mul (.neg (.lit 109742696549995732949258228637899373322368)) (.atom 3))))) (.add (.mul (.atom 24) (.add (.neg (.lit 69021378683512315409968501963873430485064448)) (.add (.mul (.neg (.lit 2147941432721078892835421833764343211937192)) (.atom 24)) (.mul (.neg (.lit 12193632949999525883250914293099930369152)) (.atom 3))))) (.add (.mul (.neg (.lit 6153612822191557393337747607835539728363328)) (.atom 3)) (.neg (.lit 1924672153335901280720406086807869723092695328)))))) (.add (.mul (.atom 24) (.add (.add (.neg (.lit 2026812028395014683800750178963118259055881600)) (.mul (.neg (.lit 56683473357893955184108985789993581541174292)) (.atom 24))) (.add (.mul (.neg (.lit 1949634241955902522589335322084694540277056)) (.atom 3)) (.mul (.neg (.lit 8072585950325024385859213735704145136880)) (.mul (.atom 3) (.atom 24)))))) (.add (.neg (.lit 26700849235206040106147440371608658228607088640)) (.add (.mul (.neg (.lit 130824107894786904314488299449679351811110432)) (.atom 3)) (.mul (.neg (.lit 21338857662499170295689100012924878146016)) (.pow (.atom 3) 2))))))) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.neg (.lit 7782172793141522800525407250516746390527040)) (.add (.mul (.neg (.lit 154174077614259301101701645890883501127495)) (.atom 24)) (.mul (.neg (.lit 896953994480558265095468192856016126320)) (.atom 3))))) (.add (.lit 1093622913280222365291550823575204218188573120) (.mul (.lit 2577773724971216353192702316658972862819650) (.atom 3))))) (.add (.lit 27462513328965813522185290440017883473706240000) (.add (.mul (.lit 43071102336298133803991871497557260778215360) (.atom 3)) (.mul (.lit 15242041187499407354063642866374912961440) (.pow (.atom 3) 2)))))) (.add (.lit 171796997106511631271031699182077273624704819200) (.add (.mul (.lit 767683569213428156456540510258317283732568) (.pow (.atom 3) 2)) (.mul (.lit 631603721234048559188961436663033888365035520) (.atom 3)))))) (.lit 598323784374889207207118751489556508026560))
theorem pivot1_3 : testT tab1_3 (.sub (.atom 13) sol1_3) (.div (.lit 339889) (.lit 800537160)) lineB2=true := by
  decide +kernel
theorem take1_3 (f : Facts σ) (g : Marks1 σ) : σ 13=ev σ sol1_3 :=
  step f (path1_3 f g) (.div (.lit 339889) (.lit 800537160)) (useB2 f) pivot1_3

noncomputable def tab1_4 : Vec := update tab1_3 13 sol1_3
theorem path1_4 (f : Facts σ) (g : Marks1 σ) : Input σ tab1_4 :=
  amend f (path1_3 f g) (take1_3 f g)

noncomputable def sol1_4 : Term55 := (.div (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.neg (.lit 2737540036308758620423433045441837181195765321216)) (.add (.mul (.neg (.lit 36757476835703147284848474856033845031881921792)) (.atom 11)) (.mul (.lit 791574070215119221762999603165168179774240384) (.atom 3))))) (.add (.mul (.atom 24) (.add (.neg (.lit 81292293622701580283735611707399828458188452096)) (.add (.mul (.lit 11798187300055280362320080006088241350935826696) (.atom 24)) (.mul (.lit 87952674468346580195888844796129797752693376) (.atom 3))))) (.add (.neg (.lit 77797715311422773576060840848237544520115553797536)) (.mul (.lit 37758376726947055729911919085067930621274479744) (.atom 3)))))) (.add (.mul (.atom 3) (.add (.add (.lit 1059243727558569039625580466496847402788159239456) (.mul (.lit 18248584982714649789057878463617839049172218688) (.atom 24))) (.add (.mul (.lit 153917180319606515342805478393227146067213408) (.atom 3)) (.mul (.lit 58227562459694400895202508675633998872315440) (.pow (.atom 24) 2))))) (.add (.neg (.lit 603946582722539317120387646123774346850240396538880)) (.add (.mul (.lit 9231584306722975719745406530877330895192335233920) (.atom 24)) (.mul (.lit 1032235180380926238470542980629084107645146102756) (.pow (.atom 24) 2))))))) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.lit 54117766955362072856993390629910400255525299520) (.add (.mul (.lit 1066758460196456988622811129293971224757834435) (.atom 24)) (.mul (.lit 6469729162188266766133612075070444319146160) (.atom 3))))) (.add (.lit 7821859240767749287593903810160216958766289319680) (.mul (.neg (.lit 18465186244392318913505982029475964098519276450)) (.atom 3))))) (.add (.neg (.lit 31795115489107414792843029466565999034173070336000)) (.add (.mul (.neg (.lit 216728456744585412078032705198149807049309154240)) (.atom 3)) (.mul (.neg (.lit 109940843085433225244861055995162247190866720)) (.pow (.atom 3) 2)))))) (.add (.lit 2209517573243363795736106116803316977283921986150400) (.add (.mul (.neg (.lit 5450095893163817190570589142463639706518141864)) (.pow (.atom 3) 2)) (.mul (.lit 1366600402800228369667677821219134791293305213440) (.atom 3)))))) (.lit 697645532581120815603500464236822888358968960))
theorem pivot1_4 : testT tab1_4 (.sub (.atom 17) sol1_4) (.div (.neg (.lit 1)) (.lit 4)) lineR2=true := by
  decide +kernel
theorem take1_4 (f : Facts σ) (g : Marks1 σ) : σ 17=ev σ sol1_4 :=
  step f (path1_4 f g) (.div (.neg (.lit 1)) (.lit 4)) (useR2 f) pivot1_4

noncomputable def tab1_5 : Vec := update tab1_4 17 sol1_4
theorem path1_5 (f : Facts σ) (g : Marks1 σ) : Input σ tab1_5 :=
  amend f (path1_4 f g) (take1_4 f g)

noncomputable def sol1_5 : Term55 := (.div (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.add (.lit 5100191218883824604043957793044359248854995473838728320) (.mul (.lit 53021144665636675392339551521195192797231217625222400) (.atom 11))) (.add (.mul (.neg (.lit 603332924895748257265615206438975403104015503433600)) (.atom 3)) (.mul (.lit 4159534467312173209246120012837106383431834365392896) (.atom 24))))) (.add (.mul (.atom 24) (.add (.lit 777717222326936538387775705417516724457578323965497088) (.add (.mul (.neg (.lit 3994503017920732741663123321457193715479674423194200)) (.atom 24)) (.mul (.lit 578408011893357530704080534609856405513305908807808) (.atom 3))))) (.add (.lit 197712438444403519466374080944538623762943792058386045600) (.mul (.neg (.lit 31323830307680545401778706758123492857770926624243200)) (.atom 3)))))) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.neg (.lit 623856328755318065593080359195038433342020288439237052)) (.add (.mul (.lit 27335418794199687408015235560645900838507967004912) (.atom 3)) (.mul (.lit 12632987061994636298995267120421114419744528835209152) (.atom 24))))) (.add (.lit 23641516689111592640068989163681615845096154052247155328) (.mul (.lit 19125889303546895927476095690853068598455387654712128) (.atom 3))))) (.add (.lit 3348366671256783158512116829420906343898776960570286631680) (.add (.mul (.neg (.lit 1035671730636990240725776816110123104926612261177947840)) (.atom 3)) (.mul (.neg (.lit 117314735396395494468314067918689661714669681223200)) (.pow (.atom 3) 2))))))) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.lit 343884611486797097410869811603662353816534531545054752) (.add (.mul (.neg (.lit 580727628196553296771582513374990971478017289977625)) (.atom 24)) (.mul (.lit 42547235826655374459580252658833265836024283447280) (.atom 3))))) (.add (.neg (.lit 20519783623394313732565949427719843892968444694493738330)) (.mul (.lit 25683360376217034890829207810542241888329908645334886) (.atom 3))))) (.add (.lit 166048256808230284110208137209174868064153137727498539840) (.add (.mul (.lit 663114633936958030556717684956836141013741560143560992) (.atom 3)) (.mul (.lit 209299434703272943864719334614961958360330488992096) (.pow (.atom 3) 2)))))) (.add (.lit 15569930369288128622824028434720173491485470614349781094400) (.add (.mul (.neg (.lit 15380172087655750492702506392744476292348071560260916480)) (.atom 3)) (.mul (.lit 2982231645302458970052846305974695658948864766308920) (.pow (.atom 3) 2))))))) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.mul (.atom 24) (.add (.neg (.lit 22001579540246860327785878877050132181153740487275310)) (.add (.mul (.lit 906765472338095478862672108542453316053969353943720) (.atom 24)) (.mul (.lit 5275380433963962709127741217162752001107502817920) (.atom 3))))) (.add (.neg (.lit 8793835777711524000819788530056185938298563163900075520)) (.mul (.neg (.lit 15558181155711298684564669465477918285599792061081200)) (.atom 3))))) (.add (.neg (.lit 534209923096137874389399893496079569591083056067502032800)) (.add (.mul (.neg (.lit 137727687951441805679329420029667680035595164977947855)) (.atom 3)) (.mul (.neg (.lit 89645139381727870888925000276661775504996430288640)) (.pow (.atom 3) 2)))))) (.add (.neg (.lit 4007389837209426178611167036006784515939655758758306483200)) (.add (.mul (.neg (.lit 4190599774295955059035555583124641262546540458807692320)) (.atom 3)) (.mul (.neg (.lit 3664483268136734228466949634925043826841616295446128)) (.pow (.atom 3) 2)))))) (.add (.neg (.lit 81797837361474858772468093448447000513010384579548823552000)) (.add (.mul (.lit 40617837855282121359995360554853775767413580084656320) (.pow (.atom 3) 2)) (.mul (.neg (.lit 121121669493614152364771139527347824396925042279022131200)) (.atom 3)))))) (.lit 237122042423464572894658169288989494701441600845440))
theorem pivot1_5 : testT tab1_5 (.sub (.atom 21) sol1_5) (.div (.lit 1) (.lit 4)) lineH2=true := by
  decide +kernel
theorem take1_5 (f : Facts σ) (g : Marks1 σ) : σ 21=ev σ sol1_5 :=
  step f (path1_5 f g) (.div (.lit 1) (.lit 4)) (useH2 f) pivot1_5

noncomputable def tab1_6 : Vec := update tab1_5 21 sol1_5
theorem path1_6 (f : Facts σ) (g : Marks1 σ) : Input σ tab1_6 :=
  amend f (path1_5 f g) (take1_5 f g)

noncomputable def result1B : Term55 := (.sub (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.mul (.mul (.neg (.lit 91043744537913079544016)) (.atom 3)) (.atom 24)) (.mul (.mul (.lit 182087489075826159088032) (.atom 3)) (.atom 11))) (.mul (.lit 4489665284695128829589760) (.atom 3))) (.mul (.mul (.lit 53576846651433325458480) (.pow (.atom 24) 2)) (.atom 11))) (.mul (.lit 15834050789470655813785461) (.pow (.atom 24) 2))) (.mul (.mul (.lit 12000694246812019358866432) (.atom 24)) (.atom 11))) (.mul (.lit 168642147017305325972405600) (.atom 24))) (.mul (.lit 728349956303304636352128) (.pow (.atom 11) 3))) (.mul (.lit 36817084304215772034819264) (.pow (.atom 11) 2))) (.mul (.lit 858708623930204202477020160) (.atom 11))) (.lit 1258904527682504154536448000))
theorem finish1B : testT tab1_6 result1B (.lit 45521872268956539772008) lineW2=true := by
  decide +kernel
theorem get1B (f : Facts σ) (g : Marks1 σ) :
    SlowUa.row1B (σ 3) (σ 11) (σ 24)=0 := by
  have p := lin f (path1_6 f g) (.lit 45521872268956539772008) (useW2 f) finish1B
  change (((((((((((((-((91043744537913079544016:ℕ):F))*(σ 3))*(σ 24))+((((182087489075826159088032:ℕ):F)*(σ 3))*(σ 11)))-(((4489665284695128829589760:ℕ):F)*(σ 3)))+((((53576846651433325458480:ℕ):F)*((σ 24)^2))*(σ 11)))-(((15834050789470655813785461:ℕ):F)*((σ 24)^2)))+((((12000694246812019358866432:ℕ):F)*(σ 24))*(σ 11)))-(((168642147017305325972405600:ℕ):F)*(σ 24)))+(((728349956303304636352128:ℕ):F)*((σ 11)^3)))+(((36817084304215772034819264:ℕ):F)*((σ 11)^2)))+(((858708623930204202477020160:ℕ):F)*(σ 11)))-((1258904527682504154536448000:ℕ):F))=0 at p
  simpa only [SlowUa.row1B,Nat.cast_ofNat] using p

end CommonTT
end QSR.Integration.Ord.AxisField.Lower
