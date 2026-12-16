import Base0au
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Labels0au
open PackT
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]

noncomputable def j6c : Term55 := (.add (.add (.add (.add (.mul (.mul (.mul (.neg (.lit 12)) (.atom 4)) (.atom 0)) (.atom 2)) (.add (.mul (.mul (.lit 152) (.atom 4)) (.atom 0)) (.neg (.mul (.mul (.lit 192) (.atom 4)) (.atom 6))))) (.add (.neg (.mul (.mul (.lit 24) (.pow (.atom 5) 2)) (.atom 0))) (.add (.neg (.mul (.mul (.lit 48) (.pow (.atom 5) 2)) (.pow (.atom 3) 2))) (.neg (.mul (.mul (.lit 144) (.pow (.atom 5) 2)) (.atom 1)))))) (.add (.add (.mul (.mul (.mul (.lit 334) (.atom 5)) (.atom 0)) (.atom 3)) (.add (.mul (.mul (.mul (.lit 80) (.atom 5)) (.atom 0)) (.atom 2)) (.neg (.mul (.mul (.lit 608) (.atom 5)) (.atom 0))))) (.add (.mul (.mul (.lit 192) (.atom 5)) (.pow (.atom 3) 3)) (.add (.mul (.mul (.mul (.lit 576) (.atom 5)) (.atom 3)) (.atom 1)) (.mul (.mul (.lit 576) (.atom 5)) (.atom 6)))))) (.add (.add (.add (.mul (.mul (.mul (.lit 108) (.pow (.atom 0) 2)) (.atom 3)) (.atom 2)) (.add (.neg (.mul (.mul (.lit 1296) (.pow (.atom 0) 2)) (.atom 3))) (.mul (.mul (.lit 60) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)))) (.add (.neg (.mul (.mul (.lit 979) (.pow (.atom 0) 2)) (.atom 2))) (.add (.mul (.lit 4068) (.pow (.atom 0) 2)) (.neg (.mul (.mul (.lit 134) (.atom 0)) (.pow (.atom 3) 2)))))) (.add (.add (.neg (.mul (.mul (.mul (.lit 88) (.atom 0)) (.atom 3)) (.atom 2))) (.add (.mul (.mul (.lit 168) (.atom 0)) (.atom 3)) (.mul (.mul (.lit 2850) (.atom 0)) (.atom 1)))) (.add (.neg (.mul (.lit 192) (.pow (.atom 3) 4))) (.add (.mul (.mul (.lit 384) (.atom 3)) (.atom 6)) (.mul (.lit 1728) (.pow (.atom 1) 2)))))))
theorem readj6 (M U X T H L V G : E) :
    ev (env M U X T H L V G) j6c = j6 M U X T H L V G := rfl
noncomputable def a6c : Term55 := (.add (.add (.add (.mul (.lit 31210652996809942892544) (.pow (.atom 4) 2)) (.add (.neg (.mul (.mul (.lit 71651982282573924532224) (.atom 4)) (.pow (.atom 5) 2))) (.neg (.mul (.mul (.lit 331247036876210929926144) (.atom 4)) (.atom 5))))) (.add (.neg (.mul (.mul (.lit 12085370950150096787865600) (.atom 4)) (.atom 6))) (.add (.mul (.lit 43966734879010608580608) (.atom 4)) (.neg (.mul (.lit 147710089390723405185024) (.pow (.atom 5) 4)))))) (.add (.add (.neg (.mul (.lit 643421621218272752959488) (.pow (.atom 5) 3))) (.add (.neg (.mul (.lit 937837137371852874498048) (.pow (.atom 5) 2))) (.mul (.mul (.lit 36256112850450290363596800) (.atom 5)) (.atom 6)))) (.add (.neg (.mul (.lit 1536208820884058467259904) (.atom 5))) (.add (.neg (.mul (.lit 11078256704304255388876800) (.atom 6))) (.neg (.lit 523839374847208999058261))))))
theorem reada6 (H L V G : E) :
    ev (ref H L V G) a6c = a6 H L V G := rfl

theorem checka6 : test aMap 62944640365365087436800 j6c a6c=true := by decide +kernel

theorem applya6 [CharZero E] (H L V G : E)
    (e : j6 (aM L) (aU (aM L) H L) (aX L) (aT L) H L V G=0) :
    a6 H L V G=0 := by
  rw [← reada6]
  apply apply_test _ _ _ _ H L V G checka6
  exact e

noncomputable def b6c : Term55 := (.add (.add (.add (.mul (.mul (.lit 580071400277399602820005399911062570300497797807665448495250084348909584384) (.pow (.atom 4) 2)) (.pow (.atom 5) 2)) (.add (.neg (.mul (.mul (.lit 9351822473861861505721593133549033793149405204018879690694390735515938717696) (.pow (.atom 4) 2)) (.atom 5))) (.mul (.lit 37692163215082067011156772305401912061609675382859426285720510955063613587456) (.pow (.atom 4) 2)))) (.add (.add (.mul (.mul (.lit 44829560209667191637437804730381091346526317547763875647830670776359914045440) (.atom 4)) (.pow (.atom 5) 3)) (.mul (.mul (.lit 353840137973257897976856813058203051498248164189622695352299603467069466607616) (.atom 4)) (.pow (.atom 5) 2))) (.add (.neg (.mul (.mul (.lit 3577850183883245253289751122783940863912506799988188483512529012312363083759616) (.atom 4)) (.atom 5))) (.neg (.mul (.mul (.lit 135928388707048600993303504354545227260777347609384475552859615264095233638400) (.atom 4)) (.atom 6)))))) (.add (.add (.add (.neg (.mul (.lit 19887015289825689144501487893405685947114676986522739060922905810867850755776512) (.atom 4))) (.mul (.lit 868547372028238480217112761050653073868726720900549839371469362382579433472000) (.pow (.atom 5) 4))) (.add (.mul (.lit 28408485824570526432563663196733499878679364216247473390747383101257697701396480) (.pow (.atom 5) 3)) (.mul (.lit 319269984372180354101725472992628166116041287746929943439578527134443808431579136) (.pow (.atom 5) 2)))) (.add (.add (.mul (.mul (.lit 407785166121145802979910513063635681782332042828153426658578845792285700915200) (.atom 5)) (.atom 6)) (.mul (.lit 1583122675279312585470150271732478556626699225417829893289014745804568029977306112) (.atom 5))) (.add (.mul (.lit 2091236565902146023621727957134289109368449702096661891765876180458215886028800) (.atom 6)) (.lit 2047664623454723617754202772604339519392457155302329980649718899773347801744510531)))))
theorem readb6 (H L V G : E) :
    ev (ref H L V G) b6c = b6 H L V G := rfl

theorem checkb6 : test bMap 707960357849211463506789085179923058649882018798877476837810496167162675200 j6c b6c=true := by decide +kernel

theorem applyb6 [CharZero E] (H L V G : E)
    (e : j6 (bM L) (bU (bM L) H L) (bX L) (bT L) H L V G=0) :
    b6 H L V G=0 := by
  rw [← readb6]
  apply apply_test _ _ _ _ H L V G checkb6
  exact e


end QSR.Integration.Ord.AxisField.Lower.Labels0au
