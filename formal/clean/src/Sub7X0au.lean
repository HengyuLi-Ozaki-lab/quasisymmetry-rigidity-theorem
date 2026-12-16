import Base0au
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Labels0au
open PackT
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]

noncomputable def j7c : Term55 := (.add (.add (.add (.add (.add (.mul (.mul (.neg (.lit 576)) (.atom 7)) (.atom 4)) (.mul (.mul (.lit 1440) (.atom 7)) (.atom 5))) (.add (.mul (.mul (.lit 2304) (.atom 7)) (.atom 3)) (.neg (.mul (.mul (.mul (.lit 6) (.atom 4)) (.atom 0)) (.atom 2))))) (.add (.add (.mul (.mul (.lit 168) (.atom 4)) (.atom 0)) (.neg (.mul (.mul (.lit 480) (.atom 4)) (.atom 6)))) (.add (.neg (.mul (.mul (.lit 48) (.pow (.atom 5) 3)) (.atom 3))) (.add (.mul (.mul (.mul (.lit 24) (.pow (.atom 5) 2)) (.atom 0)) (.atom 2)) (.neg (.mul (.mul (.lit 540) (.pow (.atom 5) 2)) (.atom 0))))))) (.add (.add (.add (.mul (.mul (.lit 48) (.pow (.atom 5) 2)) (.pow (.atom 3) 2)) (.neg (.mul (.mul (.lit 936) (.pow (.atom 5) 2)) (.atom 1)))) (.add (.neg (.mul (.mul (.mul (.mul (.lit 60) (.atom 5)) (.atom 0)) (.atom 3)) (.atom 2))) (.add (.mul (.mul (.mul (.lit 3882) (.atom 5)) (.atom 0)) (.atom 3)) (.mul (.mul (.mul (.lit 78) (.atom 5)) (.atom 0)) (.atom 2))))) (.add (.add (.neg (.mul (.mul (.lit 244) (.atom 5)) (.atom 0))) (.mul (.mul (.lit 552) (.atom 5)) (.pow (.atom 3) 3))) (.add (.mul (.mul (.mul (.lit 5544) (.atom 5)) (.atom 3)) (.atom 1)) (.add (.mul (.mul (.lit 1824) (.atom 5)) (.atom 6)) (.mul (.mul (.mul (.lit 60) (.pow (.atom 0) 2)) (.atom 3)) (.atom 2))))))) (.add (.add (.add (.add (.neg (.mul (.mul (.lit 720) (.pow (.atom 0) 2)) (.atom 3))) (.mul (.mul (.lit 27) (.pow (.atom 0) 2)) (.pow (.atom 2) 2))) (.add (.neg (.mul (.mul (.lit 1047) (.pow (.atom 0) 2)) (.atom 2))) (.mul (.lit 12940) (.pow (.atom 0) 2)))) (.add (.add (.neg (.mul (.mul (.mul (.lit 168) (.atom 0)) (.pow (.atom 3) 2)) (.atom 2))) (.neg (.mul (.mul (.lit 858) (.atom 0)) (.pow (.atom 3) 2)))) (.add (.mul (.mul (.mul (.mul (.lit 144) (.atom 0)) (.atom 3)) (.atom 1)) (.atom 2)) (.add (.neg (.mul (.mul (.mul (.lit 1728) (.atom 0)) (.atom 3)) (.atom 1))) (.neg (.mul (.mul (.mul (.lit 120) (.atom 0)) (.atom 3)) (.atom 2))))))) (.add (.add (.add (.neg (.mul (.mul (.lit 1840) (.atom 0)) (.atom 3))) (.mul (.mul (.mul (.lit 72) (.atom 0)) (.atom 1)) (.pow (.atom 2) 2))) (.add (.neg (.mul (.mul (.mul (.lit 1728) (.atom 0)) (.atom 1)) (.atom 2))) (.add (.mul (.mul (.lit 36366) (.atom 0)) (.atom 1)) (.neg (.mul (.mul (.lit 24) (.atom 0)) (.atom 2)))))) (.add (.add (.mul (.lit 108) (.atom 0)) (.neg (.mul (.lit 624) (.pow (.atom 3) 4)))) (.add (.neg (.mul (.mul (.lit 1152) (.pow (.atom 3) 2)) (.atom 1))) (.add (.neg (.mul (.mul (.lit 960) (.atom 3)) (.atom 6))) (.mul (.lit 22896) (.pow (.atom 1) 2))))))))
theorem readj7 (M U X T H L V G : E) :
    ev (env M U X T H L V G) j7c = j7 M U X T H L V G := rfl
noncomputable def a7c : Term55 := (.add (.add (.add (.mul (.mul (.neg (.lit 62153336315057640623308800)) (.atom 7)) (.atom 4)) (.add (.mul (.mul (.lit 155383340787644101558272000) (.atom 7)) (.atom 5)) (.neg (.mul (.lit 113947783244272341142732800) (.atom 7))))) (.add (.add (.mul (.lit 708927689498968702844928) (.pow (.atom 4) 2)) (.mul (.mul (.lit 149153105975970210250752) (.atom 4)) (.pow (.atom 5) 2))) (.add (.neg (.mul (.mul (.lit 2459566844472528099606528) (.atom 4)) (.atom 5))) (.neg (.mul (.mul (.lit 51794446929214700519424000) (.atom 4)) (.atom 6)))))) (.add (.add (.add (.mul (.lit 730928640018567488357376) (.atom 4)) (.neg (.mul (.lit 1024379061488912965828608) (.pow (.atom 5) 4)))) (.add (.neg (.mul (.lit 4032527889609282841214976) (.pow (.atom 5) 3))) (.neg (.mul (.lit 6237624244917346725298176) (.pow (.atom 5) 2))))) (.add (.add (.mul (.mul (.lit 196818898331015861973811200) (.atom 5)) (.atom 6)) (.neg (.mul (.lit 11017709170999431986431488) (.atom 5)))) (.add (.mul (.lit 47478243018446808809472000) (.atom 6)) (.neg (.lit 2983279693430594595708727))))))
theorem reada7 (H L V G : E) :
    ev (ref H L V G) a7c = a7 H L V G := rfl

theorem checka7 : test aMap 107905097769197292748800 j7c a7c=true := by decide +kernel

theorem applya7 [CharZero E] (H L V G : E)
    (e : j7 (aM L) (aU (aM L) H L) (aX L) (aT L) H L V G=0) :
    a7 H L V G=0 := by
  rw [← reada7]
  apply apply_test _ _ _ _ H L V G checka7
  exact e

noncomputable def b7c : Term55 := (.add (.add (.add (.add (.mul (.mul (.neg (.lit 1631140664484583211919642052254542727129328171312613706634315383169142803660800)) (.atom 7)) (.atom 4)) (.mul (.mul (.lit 4077851661211458029799105130636356817823320428281534266585788457922857009152000) (.atom 7)) (.atom 5))) (.add (.mul (.lit 50189677581651504566921470971222938624842792850319885402381028330997181264691200) (.atom 7)) (.mul (.mul (.lit 30743784214702178949460286195286316225926383283806268770248254470492207972352) (.pow (.atom 4) 2)) (.pow (.atom 5) 2)))) (.add (.add (.neg (.mul (.mul (.lit 495646591114678659803244436078098791036918475813000623606802708982344752037888) (.pow (.atom 4) 2)) (.atom 5))) (.mul (.lit 1997684650399349551591308932186301339265312795291549593143187080618371520135168) (.pow (.atom 4) 2))) (.add (.mul (.mul (.lit 2418661545340348990087668831071980674925223459947056645127714608451965671178240) (.atom 4)) (.pow (.atom 5) 3)) (.add (.mul (.mul (.lit 17623552141996656105758014479241450014887143371222885116354559149060238373552128) (.atom 4)) (.pow (.atom 5) 2)) (.neg (.mul (.mul (.lit 176957609823907311361326419516698468713114353922999264736463069895562389712273408) (.atom 4)) (.atom 5))))))) (.add (.add (.add (.neg (.mul (.mul (.lit 1359283887070486009933035043545452272607773476093844755528596152640952336384000) (.atom 4)) (.atom 6))) (.neg (.mul (.lit 992737340231977745791682254291144793835973189631717028064984322744911731906768896) (.atom 4)))) (.add (.mul (.lit 47530645579390337561090059172264550572559204956198300355305640774003150815232000) (.pow (.atom 5) 4)) (.mul (.lit 1463255881428717162840206406619567685536991189597967870228155509875212059599175680) (.pow (.atom 5) 3)))) (.add (.add (.mul (.lit 16000644429261604275300917223497710942386329307980515954869389626539940671944613888) (.pow (.atom 5) 2)) (.mul (.mul (.lit 5165278770867846837745533165472718635909539209156610071008665380035618878259200) (.atom 5)) (.atom 6))) (.add (.mul (.lit 74943191410531417463400195590623067739180994347215269662178734442360887423135169536) (.atom 5)) (.add (.neg (.mul (.lit 20912365659021460236217279571342891093684497020966618917658761804582158860288000) (.atom 6))) (.lit 115854595838324687264537271170969079802330572971358179714256536068378716068127655653))))))
theorem readb7 (H L V G : E) :
    ev (ref H L V G) b7c = b7 H L V G := rfl

theorem checkb7 : test bMap 2831841431396845854027156340719692234599528075195509907351241984668650700800 j7c b7c=true := by decide +kernel

theorem applyb7 [CharZero E] (H L V G : E)
    (e : j7 (bM L) (bU (bM L) H L) (bX L) (bT L) H L V G=0) :
    b7 H L V G=0 := by
  rw [← readb7]
  apply apply_test _ _ _ _ H L V G checkb7
  exact e


end QSR.Integration.Ord.AxisField.Lower.Labels0au
