import CombineTT
import LineATT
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

noncomputable def sol0_0 : Term55 := (.div (.add (.mul (.lit 54) (.atom 11)) (.lit 80)) (.lit 27))
theorem pivot0_0 : testT tab0_0 (.sub (.atom 12) sol0_0) (.lit 1) lineW1=true := by
  decide +kernel
theorem take0_0 (f : Facts σ) (g : Marks0 σ) : σ 12=ev σ sol0_0 :=
  step f (path0_0 f g) (.lit 1) (useW1 f) pivot0_0

noncomputable def tab0_1 : Vec := update tab0_0 12 sol0_0
theorem path0_1 (f : Facts σ) (g : Marks0 σ) : Input σ tab0_1 :=
  amend f (path0_0 f g) (take0_0 f g)

noncomputable def sol0_1 : Term55 := (.div (.add (.add (.mul (.lit 2399958) (.atom 11)) (.add (.mul (.neg (.lit 82863)) (.atom 3)) (.mul (.lit 331452) (.pow (.atom 11) 2)))) (.add (.lit 1364000) (.add (.mul (.lit 19840) (.atom 24)) (.mul (.neg (.lit 7074)) (.pow (.atom 24) 2))))) (.lit 331452))
theorem pivot0_1 : testT tab0_1 (.sub (.atom 16) sol0_1) (.div (.neg (.lit 1)) (.lit 8)) lineR1=true := by
  decide +kernel
theorem take0_1 (f : Facts σ) (g : Marks0 σ) : σ 16=ev σ sol0_1 :=
  step f (path0_1 f g) (.div (.neg (.lit 1)) (.lit 8)) (useR1 f) pivot0_1

noncomputable def tab0_2 : Vec := update tab0_1 16 sol0_1
theorem path0_2 (f : Facts σ) (g : Marks0 σ) : Input σ tab0_2 :=
  amend f (path0_1 f g) (take0_1 f g)

noncomputable def sol0_2 : Term55 := (.div (.add (.mul (.atom 11) (.add (.add (.mul (.neg (.lit 89492040)) (.pow (.atom 11) 2)) (.add (.mul (.neg (.lit 13423806)) (.atom 3)) (.neg (.lit 1104348960)))) (.add (.mul (.neg (.lit 228092544)) (.atom 24)) (.add (.mul (.lit 1909980) (.pow (.atom 24) 2)) (.mul (.neg (.lit 452431980)) (.atom 11)))))) (.add (.mul (.atom 24) (.add (.neg (.lit 222684160)) (.add (.mul (.lit 75365019) (.atom 24)) (.mul (.lit 8949204) (.atom 3))))) (.add (.mul (.lit 33145200) (.atom 3)) (.neg (.lit 375372800))))) (.lit 8949204))
theorem pivot0_2 : testT tab0_2 (.sub (.atom 20) sol0_2) (.lit 1) lineH1=true := by
  decide +kernel
theorem take0_2 (f : Facts σ) (g : Marks0 σ) : σ 20=ev σ sol0_2 :=
  step f (path0_2 f g) (.lit 1) (useH1 f) pivot0_2

noncomputable def tab0_3 : Vec := update tab0_2 20 sol0_2
theorem path0_3 (f : Facts σ) (g : Marks0 σ) : Input σ tab0_3 :=
  amend f (path0_2 f g) (take0_2 f g)

noncomputable def result0A : Term55 := (.add (.add (.sub (.sub (.sub (.sub (.add (.mul (.mul (.neg (.lit 2983068)) (.atom 3)) (.atom 24)) (.mul (.mul (.lit 2983068) (.atom 3)) (.atom 11))) (.mul (.lit 994356) (.atom 3))) (.mul (.lit 23117373) (.pow (.atom 24) 2))) (.mul (.lit 41386240) (.atom 24))) (.mul (.lit 5966136) (.pow (.atom 11) 2))) (.mul (.lit 27179064) (.atom 11))) (.lit 15276800))
theorem finish0A : testT tab0_3 result0A (.div (.lit 82863) (.lit 2)) lineJ1=true := by
  decide +kernel
theorem get0A (f : Facts σ) (g : Marks0 σ) :
    SlowUa.row0A (σ 3) (σ 11) (σ 24)=0 := by
  have p := lin f (path0_3 f g) (.div (.lit 82863) (.lit 2)) (useJ1 f) finish0A
  change ((((((((((-((2983068:ℕ):F))*(σ 3))*(σ 24))+((((2983068:ℕ):F)*(σ 3))*(σ 11)))-(((994356:ℕ):F)*(σ 3)))-(((23117373:ℕ):F)*((σ 24)^2)))-(((41386240:ℕ):F)*(σ 24)))-(((5966136:ℕ):F)*((σ 11)^2)))+(((27179064:ℕ):F)*(σ 11)))+((15276800:ℕ):F))=0 at p
  simpa only [SlowUa.row0A,Nat.cast_ofNat] using p

noncomputable def sol1_0 : Term55 := (.div (.add (.mul (.lit 679778) (.atom 11)) (.lit 16761040)) (.lit 339889))
theorem pivot1_0 : testT tab1_0 (.sub (.atom 12) sol1_0) (.lit 1) lineW1=true := by
  decide +kernel
theorem take1_0 (f : Facts σ) (g : Marks1 σ) : σ 12=ev σ sol1_0 :=
  step f (path1_0 f g) (.lit 1) (useW1 f) pivot1_0

noncomputable def tab1_1 : Vec := update tab1_0 12 sol1_0
theorem path1_1 (f : Facts σ) (g : Marks1 σ) : Input σ tab1_1 :=
  amend f (path1_0 f g) (take1_0 f g)

noncomputable def sol1_1 : Term55 := (.div (.add (.add (.mul (.lit 4612746148835495748) (.atom 11)) (.add (.mul (.neg (.lit 33482896084425018)) (.atom 3)) (.mul (.lit 133931584337700072) (.pow (.atom 11) 2)))) (.add (.neg (.lit 54066000195108350400)) (.add (.mul (.lit 219121368925175200) (.atom 24)) (.mul (.lit 9851901402265395) (.pow (.atom 24) 2))))) (.lit 133931584337700072))
theorem pivot1_1 : testT tab1_1 (.sub (.atom 16) sol1_1) (.div (.neg (.lit 1)) (.lit 8)) lineR1=true := by
  decide +kernel
theorem take1_1 (f : Facts σ) (g : Marks1 σ) : σ 16=ev σ sol1_1 :=
  step f (path1_1 f g) (.div (.neg (.lit 1)) (.lit 8)) (useR1 f) pivot1_1

noncomputable def tab1_2 : Vec := update tab1_1 16 sol1_1
theorem path1_2 (f : Facts σ) (g : Marks1 σ) : Input σ tab1_2 :=
  amend f (path1_1 f g) (take1_1 f g)

noncomputable def sol1_2 : Term55 := (.div (.add (.mul (.atom 11) (.add (.add (.mul (.neg (.lit 47395948802961265962488880)) (.atom 11)) (.add (.mul (.neg (.lit 910437445379130795440160)) (.pow (.atom 11) 2)) (.mul (.neg (.lit 136565616806869619316024)) (.atom 3)))) (.add (.neg (.lit 930852383820508611685534080)) (.add (.mul (.neg (.lit 12298602018662454853077632)) (.atom 24)) (.mul (.neg (.lit 66971058314291656823100)) (.pow (.atom 24) 2)))))) (.add (.mul (.atom 24) (.add (.lit 161594650730336524398200800) (.add (.mul (.lit 15517188774174661392728481) (.atom 24)) (.mul (.lit 91043744537913079544016) (.atom 3))))) (.add (.mul (.lit 5612081605868911036987200) (.atom 3)) (.lit 3182009362730528600561356800)))) (.lit 91043744537913079544016))
theorem pivot1_2 : testT tab1_2 (.sub (.atom 20) sol1_2) (.lit 1) lineH1=true := by
  decide +kernel
theorem take1_2 (f : Facts σ) (g : Marks1 σ) : σ 20=ev σ sol1_2 :=
  step f (path1_2 f g) (.lit 1) (useH1 f) pivot1_2

noncomputable def tab1_3 : Vec := update tab1_2 20 sol1_2
theorem path1_3 (f : Facts σ) (g : Marks1 σ) : Input σ tab1_3 :=
  amend f (path1_2 f g) (take1_2 f g)

noncomputable def result1A : Term55 := (.sub (.add (.sub (.sub (.sub (.add (.add (.mul (.mul (.neg (.lit 91043744537913079544016)) (.atom 3)) (.atom 24)) (.mul (.mul (.lit 91043744537913079544016) (.atom 3)) (.atom 11))) (.mul (.lit 623459650274776988964368) (.atom 3))) (.mul (.lit 15515227654681526443199781) (.pow (.atom 24) 2))) (.mul (.lit 428066188816108293661726560) (.atom 24))) (.mul (.lit 182087489075826159088032) (.pow (.atom 11) 2))) (.mul (.lit 13925099507396532516765088) (.atom 11))) (.lit 1833205760510911474545177600))
theorem finish1A : testT tab1_3 result1A (.div (.lit 3793489355746378314334) (.lit 3)) lineJ1=true := by
  decide +kernel
theorem get1A (f : Facts σ) (g : Marks1 σ) :
    SlowUa.row1A (σ 3) (σ 11) (σ 24)=0 := by
  have p := lin f (path1_3 f g) (.div (.lit 3793489355746378314334) (.lit 3)) (useJ1 f) finish1A
  change ((((((((((-((91043744537913079544016:ℕ):F))*(σ 3))*(σ 24))+((((91043744537913079544016:ℕ):F)*(σ 3))*(σ 11)))+(((623459650274776988964368:ℕ):F)*(σ 3)))-(((15515227654681526443199781:ℕ):F)*((σ 24)^2)))-(((428066188816108293661726560:ℕ):F)*(σ 24)))-(((182087489075826159088032:ℕ):F)*((σ 11)^2)))+(((13925099507396532516765088:ℕ):F)*(σ 11)))-((1833205760510911474545177600:ℕ):F))=0 at p
  simpa only [SlowUa.row1A,Nat.cast_ofNat] using p

end CommonTT
end QSR.Integration.Ord.AxisField.Lower
