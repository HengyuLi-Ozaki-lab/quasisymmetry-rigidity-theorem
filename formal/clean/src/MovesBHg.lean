import RowsBHg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 870000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

namespace Taylor
variable {s : K} {p : Params}

theorem checkZ : zeroCheck ((((trim (phase5.code.mul phase4.rate.code)).plus force.code).plus (trim (phase4.code.mul phase4.code)).neg).plus (trim ((trim ((PackT.Data.lit 2).mul phase0.code)).mul phase10.code)).neg)=true := by decide +kernel
theorem moveZ (f : Frame O s (point p s)) :
    Small O s ((((phase5.atK p s*phase4.rate.atK p s)+force.atK p s)-(phase4.atK p s*phase4.atK p s))-((2*phase0.atK p s)*phase10.atK p s)) := by
  have a := (((((phase5.valid f).mul (phase4.rate.valid f)).plus (force.valid f)).plus ((phase4.valid f).mul (phase4.valid f)).neg).plus (((Valid.lit f 2).mul (phase0.valid f)).mul (phase10.valid f)).neg).zero checkZ
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastHgB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 870000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

namespace Taylor
variable {s : K} {p : Params}

theorem checkX0 : zeroCheck (phase6.code.plus (trim (phase5.code.mul phase5.rate.code)))=true := by decide +kernel
theorem moveX0 (f : Frame O s (point p s)) :
    Small O s (phase6.atK p s+(phase5.atK p s*phase5.rate.atK p s)) := by
  have a := ((phase6.valid f).plus ((phase5.valid f).mul (phase5.rate.valid f))).zero checkX0
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkX1 : zeroCheck (phase7.code.plus (trim (phase5.code.mul phase6.rate.code)))=true := by decide +kernel
theorem moveX1 (f : Frame O s (point p s)) :
    Small O s (phase7.atK p s+(phase5.atK p s*phase6.rate.atK p s)) := by
  have a := ((phase7.valid f).plus ((phase5.valid f).mul (phase6.rate.valid f))).zero checkX1
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkX2 : zeroCheck (phase8.code.plus (trim (phase5.code.mul phase7.rate.code)))=true := by decide +kernel
theorem moveX2 (f : Frame O s (point p s)) :
    Small O s (phase8.atK p s+(phase5.atK p s*phase7.rate.atK p s)) := by
  have a := ((phase8.valid f).plus ((phase5.valid f).mul (phase7.rate.valid f))).zero checkX2
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkX3 : zeroCheck (phase9.code.plus (trim (phase5.code.mul phase8.rate.code)))=true := by decide +kernel
theorem moveX3 (f : Frame O s (point p s)) :
    Small O s (phase9.atK p s+(phase5.atK p s*phase8.rate.atK p s)) := by
  have a := ((phase9.valid f).plus ((phase5.valid f).mul (phase8.rate.valid f))).zero checkX3
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastHgB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 870000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

namespace Taylor
variable {s : K} {p : Params}

theorem checkT0 : zeroCheck (phase11.code.plus (trim (phase5.code.mul (phase10.rate.code.plus phase10.code.neg))))=true := by decide +kernel
theorem moveT0 (f : Frame O s (point p s)) :
    Small O s (phase11.atK p s+(phase5.atK p s*(phase10.rate.atK p s-phase10.atK p s))) := by
  have a := ((phase11.valid f).plus ((phase5.valid f).mul ((phase10.rate.valid f).plus (phase10.valid f).neg))).zero checkT0
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkT1 : zeroCheck (phase12.code.plus (trim (phase5.code.mul (phase11.rate.code.plus phase11.code.neg))))=true := by decide +kernel
theorem moveT1 (f : Frame O s (point p s)) :
    Small O s (phase12.atK p s+(phase5.atK p s*(phase11.rate.atK p s-phase11.atK p s))) := by
  have a := ((phase12.valid f).plus ((phase5.valid f).mul ((phase11.rate.valid f).plus (phase11.valid f).neg))).zero checkT1
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkT2 : zeroCheck (phase13.code.plus (trim (phase5.code.mul (phase12.rate.code.plus phase12.code.neg))))=true := by decide +kernel
theorem moveT2 (f : Frame O s (point p s)) :
    Small O s (phase13.atK p s+(phase5.atK p s*(phase12.rate.atK p s-phase12.atK p s))) := by
  have a := ((phase13.valid f).plus ((phase5.valid f).mul ((phase12.rate.valid f).plus (phase12.valid f).neg))).zero checkT2
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

theorem checkT3 : zeroCheck (phase14.code.plus (trim (phase5.code.mul (phase13.rate.code.plus phase13.code.neg))))=true := by decide +kernel
theorem moveT3 (f : Frame O s (point p s)) :
    Small O s (phase14.atK p s+(phase5.atK p s*(phase13.rate.atK p s-phase13.atK p s))) := by
  have a := ((phase14.valid f).plus ((phase5.valid f).mul ((phase13.rate.valid f).plus (phase13.valid f).neg))).zero checkT3
  simpa only [sub_eq_add_neg,Nat.cast_ofNat] using a

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastHgB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 870000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

namespace Taylor
open FastGe

theorem tip (p : Params) (n d : ℕ) (e : Expr68) :
    (Curve.mk (.add (.lit n) (.mul (.atom 1) e)) d).start p=(n:ℂ)/d := by
  change ((n:ℂ)+0*e.read (seed p))/d=_
  rw [zero_mul,add_zero]

theorem dip (p : Params) (d : ℕ) (e : Expr68) :
    (Curve.mk (.mul (.atom 1) e) d).start p=0 := by
  change 0*e.read (seed p)/d=0
  rw [zero_mul,zero_div]

theorem start4 (p : Params) : phase4.start p=1 := by
  unfold phase4;rw [tip];norm_num

theorem start5 (p : Params) : phase5.start p=7/16 := by
  unfold phase5;rw [tip];norm_num

theorem start6 (p : Params) : phase6.start p=0 := by
  unfold phase6;rw [dip]

theorem start7 (p : Params) : phase7.start p=0 := by
  unfold phase7;rw [dip]

theorem start8 (p : Params) : phase8.start p=0 := by
  unfold phase8;rw [dip]

theorem start9 (p : Params) : phase9.start p=0 := by
  unfold phase9;rw [dip]

theorem start10 (p : Params) : phase10.start p=1 := by
  unfold phase10;rw [tip];norm_num

theorem start11 (p : Params) : phase11.start p=7/16 := by
  unfold phase11;rw [tip];norm_num

theorem start12 (p : Params) : phase12.start p=49/256 := by
  unfold phase12;rw [tip];norm_num

theorem start13 (p : Params) : phase13.start p=343/4096 := by
  unfold phase13;rw [tip];norm_num

theorem start14 (p : Params) : phase14.start p=2401/65536 := by
  unfold phase14;rw [tip];norm_num

theorem fixed2 : rigid fault2.body=true := by decide +kernel
theorem fixed3 : rigid fault3.body=true := by decide +kernel
theorem fixed4 : rigid fault4.body=true := by decide +kernel
theorem fixed5 : rigid fault5.body=true := by decide +kernel

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastHgB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 870000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

namespace Taylor
open FastGe
noncomputable def multiplier2 : Expr68 := (.add (.add (.lit 170154340287305348374978960899598636583327323606840944037407071909313343963641770600612137176946381786609254401355650513551496962598350969515946824147372816061098425840851139154598022960213699992433831761703960213821546354622033225150676777639845834700162021402458493041614960863077878246355075474368407636741100738154514420134166472692812673754400128) (.add (.mul (.neg (.lit 282399174489516116279107071965178064716299485809392846407112434803711713610678738465649622093084501423934786183681006822809074209332971779537374258848811298500988715754355623370101093988099889348876245204196692133876861742135892614646389758540135463530766049835407428203437218328153528308312679705660429342951636901020783750763572694285980991488000)) (.atom 4)) (.mul (.neg (.lit 5333534614109024176242208706372848912594657569011704402575348105332675069176175008237360550785903444837671722026952102424650347983476515774998665157446717422564759175504640828201459893864527554578981911791020041757258241723600146597288969254147602890886427841095068452254640164616511361327704635842290027215129842971964101762340215863866560000000)) (.atom 5)))) (.add (.add (.mul (.neg (.lit 42524592782244240836381370966116942760125812876805946661453966846387009063432304192287589675140903367023684081016462181892656768664832175903153460821892982921401796827209069852544778380614508634678156155268053660540503815449967579967435725930361267750697050402154997744422208083171362379865283665016322778109868622548536327067200000000000000)) (.pow (.atom 5) 2)) (.mul (.lit 63140758502116394365440226169331453086365438554789076306027538018559010320602191682894454766286527541984247054902317136056688470692077106860800156318478312952923766831410305002734578281475166680935605692419219785590005328733051198457230492871009406359755092192677925782441817068520902677952570405828866404019550005878095414628269884270743436915625) (.atom 3))) (.add (.mul (.neg (.lit 3167666741666875252064080062648013027519385233467113930697596191772509267532882120285112039821080360018119091016139624184513641146521874271632701068185502277080411450085480520376344718889923806502532484506783659408237011292526951459910934061816752723817559472888826485170039603529867313751255415872303355586460132074504315451429110171875000000)) (.mul (.atom 3) (.atom 5))) (.mul (.lit 9377447684635481387459897340556492570896729322322261623957158722376145223224069633928752421796357700535484552504031119156423282196748576589208068222329990613356187101251016230636961966818352322431128383872618939648777022834345151631511688930176425372551007855051065172439648609865639804300170986482428790468383954085063038147081338880000000000) (.mul (.atom 4) (.atom 5))))))
noncomputable def multiplier3 : Expr68 := (.add (.add (.lit 301022794902800075072065300451127960063750196724535258389897707444269007148436975972008538819715009684327191724694183680967654997507310506603187317496313830283362993988240299304457667334100068797387252870672963795504531090164421360498935886028633944875325432104792569126277504840938842724329384071405524944442756099601093399970265837800361557440) (.add (.mul (.neg (.lit 32656490321920814017329941900455339678650101307690295529816443485493063367214640078084970560961707208363652709565486226444651665191452387288103474433248324202232727971757274544005055030473725076293476996137185473326262448671574118351784681516425096585467931431690213560415565698791895696970885695470974684861087342460527697193612254445687500)) (.atom 3)) (.mul (.neg (.lit 1336959953688632534437515355642957787751468391402973893473523065674435319724248583833142160848289919720716490480747431316695293838907502675277473755672391627933364649630918203628518578441323321951855562841371652063748253342861319359954349679988815428945532406208291895589104148817663356914508459661834056700345849510371968000000000000000)) (.pow (.atom 5) 2)))) (.add (.add (.mul (.lit 20026560009518078036860318074207585028937248331936171909068372735779546055300619852891848220207264220639032639439197744779966800533815336734479245311857416005214870297465318990207784146089993360315295028083650490866417133768932943302990474719672698501685638495401355310677973078846066962798724889805911014859897588923177482129988234400000000) (.atom 5)) (.mul (.lit 59279898771331501950100400105138501965284552462916199766810654899923629036994887603920443379377245636400298245518373815359157772875862644633581857000090924013788299173743120294142574876720082960354521149348776121872771815849169692433758636769710657798076945771908935302377872966368323159462177643669122874748174833056464533201420429885440000) (.atom 4))) (.add (.mul (.neg (.lit 4456275133020302850577634695642021530436333526790127698073176372920566199659510890473520767314765751480213562886098111378065317071989909525944746136750323160448079504262572306805008419995871205271597006430631586174570307114159934401598091404849068014542282815165580898811305505822234708361110845055650336749704260739334620774400000000000)) (.mul (.atom 4) (.atom 5))) (.mul (.lit 1638321755175738284516644099208920276142820711582979980718264446134299921388467452527055136947543773519249548996707166302022795103824449745181719480161242041127691053280961898295790119203821539935346994738478475663618822622094080883926020231810594622545982016400921496719895791481537692923409866740468322261053308120114351636562500000000) (.mul (.atom 3) (.atom 5))))))
noncomputable def multiplier4 : Expr68 := (.add (.neg (.lit 607511863049072885304621468794166264623281123972039572908871140612511567482791715068085587886672484919633771084961187730004025929984728776030693228673406153686216902157813720803238755057518883003643374587674422462837892706944033917833236045320420307991704003168764679979332338324484888224341193123859432076633698873855560)) (.mul (.lit 23945173963054573171268931881445700408963448148768083579860540207072460345303711700149152357876718756599929157951554800371948027427261733190524819259886081218924237092410026311676851781964942245022072486557610132343733291319627027496110251651716962540255614058597530331528863014123961589631913308872787124883100000000) (.atom 5)))
noncomputable def multiplier5 : Expr68 := (.add (.neg (.lit 970435207036825699675512476780428642308896592004228636599390978049611833192413265425338926145582839546290197708063736841463225671245178383475820487956482611114930554157602678207589011853122749151929503592586428166932616394404424913835630489842869166024977743069231904775306368482289094297963401321905)) (.mul (.lit 59158529567662125590916291750261664667428584228785493017957228239089407879960507502136030981172606283750858289318670122756540744454978679906012368317691904634760261771413922646920898983316098954584860701898779312405349179627873084691541262661030860481722467348473149599224639245633544872175000000) (.atom 5)))

noncomputable def conductor : ℕ := 43480629322743441576209925522130952630022373769758684974815071367239701368596899683764222972449760765545335754092670316469112826598825594545724363171448839172976329836504943629364879265428950048791525324423262073171878765800665616486175727388633544485416835595069998859008772265660881822239362299612703146068950682411471673109934931364787731750079687802636972817211025979339411655506768563957234699914444800
noncomputable def combination (t : ℕ) (m2 m3 m4 m5 : Expr68) (z2 z3 z4 z5 : Curve) : Expr68 :=
  .add (.add (.add (.mul m2 z2.body) (.mul m3 z3.body))
    (.add (.mul m4 z4.body) (.mul m5 z5.body)))
  (.neg (.lit t))

theorem bezout : zeroCheck (runCode ((combination conductor multiplier2 multiplier3 multiplier4 multiplier5
    fault2 fault3 fault4 fault5).term Term55.atom))=true := by decide +kernel

theorem impossible (p : Params) (s : K) (t : ℕ) (m2 m3 m4 m5 : Expr68) (z2 z3 z4 z5 : Curve)
    (nt : t≠0) (n2 : z2.den≠0) (n3 : z3.den≠0) (n4 : z4.den≠0) (n5 : z5.den≠0)
    (cert : zeroCheck (runCode ((combination t m2 m3 m4 m5 z2 z3 z4 z5).term Term55.atom))=true)
    (a : z2.atK p s=0) (b : z3.atK p s=0)
    (d : z4.atK p s=0) (e : z5.atK p s=0) : False := by
  have nz : basis (point p s)≠0 := by
    change (1:K)*1≠0
    exact mul_ne_zero one_ne_zero one_ne_zero
  have eq := zero_spec (FastGg.value_spec (point p s) nz ((combination t m2 m3 m4 m5 z2 z3 z4 z5).term Term55.atom)) nz cert
  rw [FastGg.value_term] at eq
  change m2.read (point p s)*z2.body.read (point p s)+
      m3.read (point p s)*z3.body.read (point p s)+
      (m4.read (point p s)*z4.body.read (point p s)+
      m5.read (point p s)*z5.body.read (point p s))+ -(t:K)=0 at eq
  have cut (q : Curve) (n : q.den≠0) (h : q.atK p s=0) : q.body.read (point p s)=0 :=
    (div_eq_zero_iff.mp h).resolve_right (Nat.cast_ne_zero.mpr n)
  simp only [cut z2 n2 a,cut z3 n3 b,cut z4 n4 d,cut z5 n5 e,
    mul_zero,add_zero,zero_add,neg_eq_zero] at eq
  exact (Nat.cast_ne_zero.mpr nt) eq

theorem noFault (p : Params) (s : K) (a : fault2.atK p s=0) (b : fault3.atK p s=0)
    (d : fault4.atK p s=0) (e : fault5.atK p s=0) : False :=
  impossible p s conductor multiplier2 multiplier3 multiplier4 multiplier5 fault2 fault3 fault4 fault5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    bezout a b d e

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastHgB
end
