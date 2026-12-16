import RowsAHg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgA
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

end QSR.Integration.Ord.AxisField.Lower.FastHgA
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgA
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

end QSR.Integration.Ord.AxisField.Lower.FastHgA
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgA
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

end QSR.Integration.Ord.AxisField.Lower.FastHgA
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgA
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

end QSR.Integration.Ord.AxisField.Lower.FastHgA
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgA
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
noncomputable def multiplier2 : Expr68 := (.add (.add (.lit 16933769850515002368684857295084749117752106888361322027468222422012663053529634012373051675054328942007833607417005583428453464342196847518784483419691585674900291102577975128359484397590031727193287788978669349242935068218545577478180890491215996189027748049710897407763641031172736) (.add (.mul (.neg (.lit 917656365132266968720766463232660162229586590101644125130089776106112813012338999244871865751580968706763939563128119121340671856533975534180791601662374285340397343878218302384625137411156928336586317528833383216042940319483170018459105423033479899266303917436532980388617995965625)) (.atom 3)) (.mul (.neg (.lit 100873346391650541050082201529930046308001153027207717394686654660705106094699524270643389359364718025600110132344884856296709190432748631001807059192103509186448237783751821455009347816430461387111912046615603608790684141405196790263975810891342713896317954393982400000000000000)) (.pow (.atom 5) 2)))) (.add (.add (.mul (.lit 149708881984573682118215543070505173843986341662674958359359617107025880998837719235707291741754695268079728925722214332914790073851270214055754399051989663348936592618307478600990474959026675410259594832312105515714179380630052668968554413886027684529794862921642101043314880000000) (.atom 5)) (.mul (.lit 3671426489644884025764753064875031777041413823373436327070474495360195290942163014686018591569418297139480864205661079961030391919234968245354583698119471599279579563377159239721177786668516394086959198034968663768603837077281104888487232815336404011587759960935342675700673347584000) (.atom 4))) (.add (.mul (.lit 29969105843425160781258372491417458994798060423291835442663609536739557777396842354892538615494173245242302427967169410508435178076158193983345472483303101551430839411335807709854654397325248819017302256416192844346144678385373840182436508015483925088237394068254526921875000000) (.mul (.atom 3) (.atom 5))) (.mul (.lit 10605803839505601189896790524053242551265815511446281048143520429203260583395770791078917423839718697096217109711541130467707380958157121560862127871216869928656034379466805957879487443439214811118944096414949626893081394824352354301007810364302159689332411044884285685760000000000) (.mul (.atom 4) (.atom 5))))))
noncomputable def multiplier3 : Expr68 := (.add (.add (.neg (.lit 54783920013409239018752600439336137216764350075457565891504088053181027040270913373476734235797523294786139380395826768582993619525451695397512622610585154557890612741244604826432192124226962337652405459673176758165893165759522547827052484324831663687216500836195433428454889920)) (.add (.mul (.neg (.lit 8872022379459274256836101982790966131289459250017991160339284429008189694667142981383361545525207315629508251834580720846008826788502523200742058468129887515054646956889166250625650900424954324851915995677345384091316547710023795188359896819323132691342042710163508890501120000)) (.atom 4)) (.mul (.neg (.lit 4123035332285197918662700486562314031903030081688699509992724446459234404630493152826251663226109163810257675962295809113619487091859244951449119600358680633883177508822996404515558644039950701030515529050793877972544574145046610900019624165391684507742962437944418711200000000)) (.atom 5)))) (.add (.add (.mul (.neg (.lit 7700219892427641002948163568409086291173641426963837931300719106085035498310335688738351820588168654005823783237929860498279087232256443946611999313792426964834746311065738510474585127099482299464658607811104618319247263481094483109095829533411930209334900096000000000000000)) (.pow (.atom 5) 2)) (.mul (.lit 2555628972464234429699689668342358486334172212940182555714576534255271779189345476198464698354274739608557826494757134470002446407523320591144242416169762656071054772645705907995079062060172795023003440846908287646744136676176522290907486767864085170046036183816606240672687500) (.atom 3))) (.add (.mul (.neg (.lit 83462522663660914607902782624083158230181030008704885409909873576840698234440528116544598164557271264999994449297913805920502597518668908454689043718902676340914546806203386010296339399570442031254047272228573417648243588308984250463711986806060802164901024581562500000000)) (.mul (.atom 3) (.atom 5))) (.mul (.lit 8746626120750485883903416427384850409243888532076037691766998135045948154432891765369590188983172872028528587772747281617833809756969192678239044087084287011799554399492263910267557797485017921999739119350656540021756079576607245277137466009079581271157294895923200000000000) (.mul (.atom 4) (.atom 5))))))
noncomputable def multiplier4 : Expr68 := (.add (.neg (.lit 12543023001458450528559642706138963428436122728220360303754728238201888251894591849279445813786774432971827180826552945719737426553665098006793422616442402660811735292187215570936217758797954637839411071204354754470599606491435009155013712254089166767076982440)) (.mul (.lit 251800942452282522089279867973640313720966561370687774415930432770661703487028904848774905433614222546072616559295981015875595595892629980532634093861147362376012788048731440182690653886126621610454650188907762064662572720339819630940144626505999745900000000) (.atom 5)))
noncomputable def multiplier5 : Expr68 := (.add (.neg (.lit 733885565156428922932959311570438802845621341573748745875378771453175320349478861447884121068475485133892004357921860481097540410250240077899835168711854419401899763515265559574830323106175049871218052785426254081761226179043924629956054887805)) (.mul (.lit 438243184534385056377928272847654647261878070236346070072935341584558718558863538595205884555516891886087860620467076102954833330816444189254406876481215010525522573303355167842321680272032591395566461380682157451633998133149637696675000000) (.atom 5)))

noncomputable def conductor : ℕ := 350390377827768920826164027441733604533503912602260265144063300149530916573506046667663479247610368027143885480681225891699217448913371809988727667734071994251684701330432652315190008811314648205239019705167300023302089785508976223252532367249070891377332358182564322165557690391241250862942525802972651071662863368227861299200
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

end QSR.Integration.Ord.AxisField.Lower.FastHgA
end
