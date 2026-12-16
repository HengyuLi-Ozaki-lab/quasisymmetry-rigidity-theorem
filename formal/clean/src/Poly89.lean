import Face89
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000

noncomputable def raw89P0 {F : Type} [Field F] (xx xd xf xp : F) : F :=
  (((4*(xd^2))+(4*(xp^2)))+((5*(xx^4))+(((-14)*(xd*(xx^2)))+(4*(xf*xx)))))

noncomputable def raw89P1 {F : Type} [Field F] (xx xd xf xz xp xq : F) : F :=
  (((((-10)*(xx^5))+((-32)*(xx*(xd^2))))+(((-18)*(xf*(xx^2)))+(4*(xx*xz))))+(((12*(xd*xf))+(12*(xp*xq)))+((20*(xx*(xp^2)))+(41*(xd*(xx^3))))))

noncomputable def raw89P2 {F : Type} [Field F] (xx xd xf xz xM xp xq xr : F) : F :=
  (((((-32)*(xd^3))+((12*(xf^2))+(12*(xq^2))))+(((25*(xx^6))+((-132)*(xd*(xx^4))))+(((-22)*(xz*(xx^2)))+(4*(xM*xx)))))+((((16*(xd*xz))+(16*(xp*xr)))+((40*(xd*(xp^2)))+(52*((xp^2)*(xx^2)))))+(((68*(xf*(xx^3)))+(171*((xd^2)*(xx^2))))+((((-112)*xd)*(xf*xx))+((84*xp)*(xq*xx))))))

noncomputable def raw89P3 {F : Type} [Field F] (xx xd xf xz xM xL xp xq xr xN : F) : F :=
  ((((((-75)*(xx^7))+((-870)*((xd^2)*(xx^3))))+(((-268)*(xf*(xx^4)))+(((-208)*(xf*(xd^2)))+((-124)*(xx*(xf^2))))))+((((-26)*(xM*(xx^2)))+((4*(xL*xx))+(20*(xM*xd))))+((20*(xN*xp))+((40*(xf*xz))+(40*(xq*xr))))))+((((68*(xf*(xp^2)))+((78*((xp^2)*(xx^3)))+(101*(xz*(xx^3)))))+((108*(xx*(xq^2)))+((390*(xx*(xd^3)))+(480*(xd*(xx^5))))))+(((((-172)*xd)*(xx*xz))+(((144*xp)*(xr*xx))+((204*xd)*(xp*xq))))+(((258*xd)*(xx*(xp^2)))+(((282*xp)*(xq*(xx^2)))+((714*xd)*(xf*(xx^2))))))))

noncomputable def raw89P4 {F : Type} [Field F] (xx xd xf xz xM xL xU xp xq xr xN xT : F) : F :=
  ((((((80*(xr^2))+(80*(xz^2)))+((525*(xx^8))+(780*(xd^4))))+((((-6780)*((xd^3)*(xx^2)))+((-3930)*(xd*(xx^6))))+(((-1080)*(xd*(xf^2)))+(((-940)*(xz*(xx^4)))+((-760)*(xz*(xd^2)))))))+(((((-60)*(xL*(xx^2)))+(8*(xU*xx)))+((48*(xL*xd))+((48*(xT*xp))+(108*((xp^2)*(xx^4))))))+(((120*(xM*xf))+(120*(xN*xq)))+((208*(xz*(xp^2)))+((280*(xM*(xx^3)))+(624*(xd*(xq^2))))))))+(((((744*((xd^2)*(xp^2)))+(888*((xq^2)*(xx^2))))+((1800*((xf^2)*(xx^2)))+(2300*(xf*(xx^5)))))+(((9150*((xd^2)*(xx^4)))+(((-8480)*xd)*(xf*(xx^3))))+((((-920)*xf)*(xx*xz))+((((-488)*xM)*(xd*xx))+((440*xN)*(xp*xx))))))+(((((816*xf)*(xp*xq))+((832*xd)*(xp*xr)))+(((880*xq)*(xr*xx))+(((1032*xp)*(xq*(xx^3)))+((1056*xf)*(xx*(xp^2))))))+((((1184*xp)*(xr*(xx^2)))+((1392*xd)*((xp^2)*(xx^2))))+(((2550*xd)*(xz*(xx^2)))+(((5820*xf)*(xx*(xd^2)))+((3288*xd)*(xp*(xq*xx)))))))))

noncomputable def raw89H0 {F : Type} [Field F] (xx xd xf xp xq xr : F) : F :=
  ((((-7)*(xq*(xx^2)))+(((-3)*(xp*(xx^3)))+((-2)*(xd*xq))))+(((-2)*(xr*xx))+((2*(xf*xp))+(((-15)*xd)*(xp*xx)))))

noncomputable def raw89H1 {F : Type} [Field F] (xx xd xf xz xp xq xr xN : F) : F :=
  ((((4*(xp^3))+((-14)*(xp*(xd^2))))+(((-8)*(xr*(xx^2)))+(((-4)*(xd*xr))+((-3)*(xq*(xx^3))))))+((((-2)*(xN*xx))+((4*(xp*xz))+(8*(xp*(xx^4)))))+((((-32)*xd)*(xp*(xx^2)))+((((-30)*xd)*(xq*xx))+(((-12)*xf)*(xp*xx))))))

noncomputable def raw89H2 {F : Type} [Field F] (xx xd xf xz xM xp xq xr xN xT : F) : F :=
  ((((((-88)*(xq*(xd^2)))+((-29)*(xp*(xx^5))))+(((-18)*(xN*(xx^2)))+(((-12)*(xN*xd))+((-8)*(xf*xr)))))+((((-6)*(xr*(xx^3)))+((-4)*(xT*xx)))+((8*(xq*xz))+((12*(xM*xp))+(19*(xq*(xx^4)))))))+((((56*(xq*(xp^2)))+(96*(xx*(xp^3))))+((((-220)*xp)*(xx*(xd^2)))+((((-110)*xf)*(xp*(xx^2)))+(((-96)*xd)*(xr*xx)))))+(((((-84)*xf)*(xq*xx))+(((-82)*xd)*(xq*(xx^2))))+((((-72)*xd)*(xf*xp))+((((-14)*xp)*(xx*xz))+((171*xd)*(xp*(xx^3))))))))

noncomputable def raw89H3 {F : Type} [Field F] (xx xd xf xz xM xL xp xq xr xN xT xV : F) : F :=
  (((((((-312)*(xp*(xd^3)))+((-184)*(xr*(xd^2))))+(((-64)*(xp*(xf^2)))+((-48)*(xq*(xx^5)))))+((((-20)*(xN*xf))+((-20)*(xT*(xx^2))))+(((-16)*(xT*xd))+((-6)*(xN*(xx^3))))))+(((((-4)*(xV*xx))+(16*(xL*xp)))+((20*(xM*xq))+(22*(xr*(xx^4)))))+(((63*(xp*(xx^6)))+(104*(xr*(xp^2))))+((144*(xp*(xq^2)))+(264*(xd*(xp^3)))))))+(((((564*((xp^3)*(xx^2)))+(((-456)*xd)*(xp*(xx^4))))+((((-384)*xq)*(xx*(xd^2)))+(((-332)*xd)*(xf*xq))))+(((((-192)*xf)*(xq*(xx^2)))+(((-184)*xf)*(xr*xx)))+((((-156)*xp)*(xz*(xx^2)))+(((-138)*xN)*(xd*xx)))))+((((((-100)*xd)*(xr*(xx^2)))+(((-94)*xq)*(xx*xz)))+((((-72)*xd)*(xp*xz))+((288*xd)*(xq*(xx^3)))))+((((324*xf)*(xp*(xx^3)))+((792*xq)*(xx*(xp^2))))+(((894*xp)*((xd^2)*(xx^2)))+(((-936)*xd)*(xf*(xp*xx))))))))

noncomputable def raw89G0 {F : Type} [Field F] (xx xd xf xz xp xq xr : F) : F :=
  (((((-125)*(xx^6))+(((-96)*(xd^3))+(24*(xf^2))))+(((24*(xq^2))+((-150)*(xf*(xx^3))))+((12*(xd*(xp^2)))+(24*(xd*xz)))))+(((24*(xp*xr))+((44*(xz*(xx^2)))+(80*((xd^2)*(xx^2)))))+(((292*(xd*(xx^4)))+(436*((xp^2)*(xx^2))))+((((-96)*xd)*(xf*xx))+((348*xp)*(xq*xx))))))

noncomputable def raw89G1 {F : Type} [Field F] (xx xd xf xz xM xp xq xr xN : F) : F :=
  (((((375*(xx^7))+((-1480)*(xd*(xx^5))))+(((-384)*(xf*(xd^2)))+(((-216)*(xz*(xx^3)))+((-120)*(xx*(xf^2))))))+((((-96)*(xf*(xp^2)))+((24*(xM*xd))+(24*(xN*xp))))+((44*(xM*(xx^2)))+((72*(xf*xz))+(72*(xq*xr))))))+((((304*(xx*(xd^3)))+(396*(xx*(xq^2))))+((592*(xf*(xx^4)))+((672*((xp^2)*(xx^3)))+(1008*((xd^2)*(xx^3))))))+(((((-146)*xd)*(xf*(xx^2)))+((((-32)*xd)*(xx*xz))+((396*xd)*(xp*xq))))+(((524*xp)*(xr*xx))+(((1788*xd)*(xx*(xp^2)))+((1872*xp)*(xq*(xx^2))))))))

noncomputable def raw89G2 {F : Type} [Field F] (xx xd xf xz xM xL xp xq xr xN xT : F) : F :=
  (((((((-2625)*(xx^8))+(144*(xr^2)))+((144*(xz^2))+(384*(xp^4))))+(((608*(xd^4))+((-19840)*((xd^2)*(xx^4))))+(((-5920)*(xf*(xx^5)))+(((-1776)*(xd*(xf^2)))+((-832)*(xz*(xd^2)))))))+(((((-600)*(xz*(xp^2)))+((-564)*(xM*(xx^3))))+((48*(xL*xd))+((48*(xT*xp))+(68*((xf^2)*(xx^2))))))+(((88*(xL*(xx^2)))+(192*(xM*xf)))+((192*(xN*xq))+((552*((xp^2)*(xx^4)))+(1584*(xd*(xq^2))))))))+(((((2048*(xz*(xx^4)))+(4832*((xd^3)*(xx^2))))+((4932*((xq^2)*(xx^2)))+(5564*((xd^2)*(xp^2)))))+(((14130*(xd*(xx^6)))+(((-1492)*xd)*(xz*(xx^2))))+((((-688)*xf)*(xx*xz))+(((64*xM)*(xd*xx))+((240*xf)*(xp*xq))))))+(((((1400*xN)*(xp*xx))+((2144*xd)*(xp*xr)))+(((2392*xf)*(xx*(xd^2)))+(((2920*xq)*(xr*xx))+((5320*xf)*(xx*(xp^2))))))+((((6656*xp)*(xr*(xx^2)))+((7860*xp)*(xq*(xx^3))))+(((9352*xd)*(xf*(xx^3)))+(((12436*xd)*((xp^2)*(xx^2)))+((19608*xd)*(xp*(xq*xx)))))))))

noncomputable def raw89G3 {F : Type} [Field F] (xx xd xf xz xM xL xU xp xq xr xN xT xV : F) : F :=
  (((((((-1776)*(xf^3))+((10500*(xx^9))+((-91440)*((xd^3)*(xx^3)))))+((((-70455)*(xd*(xx^7)))+((-11040)*(xz*(xx^5))))+(((-1200)*(xM*(xp^2)))+((-832)*(xx*(xz^2))))))+((((-768)*(xM*(xd^2)))+(((-696)*(xL*(xx^3)))+(48*(xU*xd))))+(((48*(xV*xp))+(88*(xU*(xx^2))))+((240*(xL*xf))+(240*(xT*xq))))))+((((480*(xM*xz))+((480*(xN*xr))+(1824*(xf*(xq^2)))))+(((3176*(xM*(xx^4)))+(3208*(xx*(xr^2))))+((3456*(xq*(xp^3)))+(4824*(xf*(xd^3))))))+(((6480*(xx*(xp^4)))+((8448*(xx*(xd^4)))+(9216*((xf^2)*(xx^3)))))+(((12792*((xq^2)*(xx^3)))+(31890*(xf*(xx^6))))+((144300*((xd^2)*(xx^5)))+(((-92660)*xd)*(xf*(xx^4))))))))+(((((((-5904)*xd)*(xf*xz))+((((-3280)*xM)*(xd*(xx^2)))+(((-1536)*xp)*(xq*xz))))+(((((-816)*xM)*(xf*xx))+(((-324)*xf)*(xz*(xx^2))))+(((192*xL)*(xd*xx))+((656*xx)*(xz*(xd^2))))))+((((1752*xT)*(xp*xx))+(((2520*xf)*(xp*xr))+((4104*xN)*(xd*xp))))+((((4704*xN)*(xq*xx))+((5628*xp)*(xq*(xx^4))))+(((6112*xx)*(xz*(xp^2)))+((7584*xd)*(xx*(xf^2)))))))+(((((8232*xd)*(xq*xr))+(((9744*xd)*((xp^2)*(xx^3)))+((10480*xN)*(xp*(xx^2)))))+((((17284*xp)*(xr*(xx^3)))+((20528*xd)*(xz*(xx^3))))+(((20900*xq)*(xr*(xx^2)))+((23400*xd)*(xf*(xp^2))))))+(((((26792*xf)*((xp^2)*(xx^2)))+((31848*xd)*(xx*(xq^2))))+(((36504*xp)*(xq*(xd^2)))+((37768*xf)*((xd^2)*(xx^2)))))+((((45504*xx)*((xd^2)*(xp^2)))+((36168*xf)*(xp*(xq*xx))))+(((43052*xd)*(xp*(xr*xx)))+((80952*xd)*(xp*(xq*(xx^2))))))))))

end QSR.Integration.Ord.AxisField.Lower
