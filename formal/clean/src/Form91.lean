import Face91
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000
set_option maxRecDepth 50000

noncomputable def form91P0 {F : Type} [Field F] (xx xd xf xp xq xee xa xw xY : F) := ((((4*(xd^2))+((4*(xp^2))+(5*(xx^4))))+(((-14)*(xd*(xx^2)))+((2*((xY^2)*(xx^2)))+(4*(xY*xq)))))+(((4*(xd*(xY^2)))+((4*(xf*xx))+((12*xY)*(xp*xx))))+((((-12)*xa)*(xee*(xw*(xx^3))))+((((-8)*xa)*(xee*(xf*xw)))+((30*(xa*xd))*(xee*(xw*xx)))))))

theorem hom91P0 {F : Type} [Field F] (ε xx xd xf xp xq xee xa xw xY : F) :
    form91P0 (ε^1*xx) (ε^2*xd) (ε^3*xf) (ε^2*xp) (ε^3*xq) (ε^1*xee) xa xw (ε^1*xY) = ε^4 * form91P0 xx xd xf xp xq xee xa xw xY := by
  unfold form91P0
  ring

noncomputable def form91P1 {F : Type} [Field F] (xx xd xf xz xp xq xr xee xa xw xY : F) := ((((((-10)*(xx^5))+((-32)*(xx*(xd^2))))+(((-18)*(xf*(xx^2)))+((2*((xY^2)*(xx^3)))+(4*(xY*xr)))))+(((4*(xf*(xY^2)))+(4*(xx*xz)))+((12*(xd*xf))+((12*(xp*xq))+(20*(xx*(xp^2)))))))+((((41*(xd*(xx^3)))+((10*xd)*(xx*(xY^2))))+(((20*xY)*(xd*xp))+(((20*xY)*(xq*xx))+((22*xY)*(xp*(xx^2))))))+(((((-8)*xa)*(xee*(xw*xz)))+(((18*xa)*(xee*(xw*(xx^4))))+((30*xa)*(xee*(xw*(xd^2))))))+(((34*xa)*(xee*(xw*(xp^2))))+((((-66)*(xa*xd))*(xee*(xw*(xx^2))))+((34*(xa*xee))*(xf*(xw*xx))))))))

theorem hom91P1 {F : Type} [Field F] (ε xx xd xf xz xp xq xr xee xa xw xY : F) :
    form91P1 (ε^1*xx) (ε^2*xd) (ε^3*xf) (ε^4*xz) (ε^2*xp) (ε^3*xq) (ε^4*xr) (ε^1*xee) xa xw (ε^1*xY) = ε^5 * form91P1 xx xd xf xz xp xq xr xee xa xw xY := by
  unfold form91P1
  ring

noncomputable def form91P2 {F : Type} [Field F] (xx xd xf xz xM xp xq xr xN xee xa xw xY : F) := (((((((-32)*(xd^3))+(12*(xf^2)))+((12*(xq^2))+(25*(xx^6))))+((((xY^2)*(xx^4))+((-132)*(xd*(xx^4))))+(((-22)*(xz*(xx^2)))+((4*(xM*xx))+(4*(xN*xY))))))+((((4*(xz*(xY^2)))+(10*((xY^2)*(xd^2))))+((16*(xd*xz))+(16*(xp*xr))))+(((40*(xd*(xp^2)))+(52*((xp^2)*(xx^2))))+((68*(xf*(xx^3)))+((171*((xd^2)*(xx^2)))+(((-112)*xd)*(xf*xx)))))))+((((((16*xd)*((xY^2)*(xx^2)))+((16*xf)*(xx*(xY^2))))+(((26*xY)*(xp*(xx^3)))+((28*xY)*(xf*xp))))+((((28*xY)*(xr*xx))+((40*xY)*(xd*xq)))+(((52*xY)*(xq*(xx^2)))+(((84*xp)*(xq*xx))+(((-36)*xa)*(xee*(xw*(xx^5))))))))+((((((-8)*xM)*(xa*(xee*xw)))+((94*xY)*(xd*(xp*xx))))+((((-162)*(xa*xee))*(xw*(xx*(xd^2))))+(((-100)*(xa*xee))*(xf*(xw*(xx^2))))))+((((38*(xa*xee))*(xw*(xx*xz)))+((94*(xa*xd))*(xee*(xf*xw))))+(((110*(xa*xee))*(xp*(xq*xw)))+(((171*(xa*xd))*(xee*(xw*(xx^3))))+((230*(xa*xee))*(xw*(xx*(xp^2))))))))))

theorem hom91P2 {F : Type} [Field F] (ε xx xd xf xz xM xp xq xr xN xee xa xw xY : F) :
    form91P2 (ε^1*xx) (ε^2*xd) (ε^3*xf) (ε^4*xz) (ε^5*xM) (ε^2*xp) (ε^3*xq) (ε^4*xr) (ε^5*xN) (ε^1*xee) xa xw (ε^1*xY) = ε^6 * form91P2 xx xd xf xz xM xp xq xr xN xee xa xw xY := by
  unfold form91P2
  ring

noncomputable def form91P3 {F : Type} [Field F] (xx xd xf xz xM xL xp xq xr xN xT xee xa xw xY : F) := (((((((-75)*(xx^7))+(((-870)*((xd^2)*(xx^3)))+((-268)*(xf*(xx^4)))))+((((-208)*(xf*(xd^2)))+((-124)*(xx*(xf^2))))+(((-26)*(xM*(xx^2)))+(4*(xL*xx)))))+(((4*(xM*(xY^2)))+((4*(xT*xY))+(20*(xM*xd))))+(((20*(xN*xp))+(40*(xf*xz)))+((40*(xq*xr))+(68*(xf*(xp^2)))))))+((((78*((xp^2)*(xx^3)))+((101*(xz*(xx^3)))+(108*(xx*(xq^2)))))+(((390*(xx*(xd^3)))+(480*(xd*(xx^5))))+((((-172)*xd)*(xx*xz))+((12*xd)*((xY^2)*(xx^3))))))+((((15*xY)*(xp*(xx^4)))+(((22*xx)*(xz*(xY^2)))+((32*xf)*((xY^2)*(xx^2)))))+((((36*xN)*(xY*xx))+((36*xY)*(xp*xz)))+(((36*xd)*(xf*(xY^2)))+((42*xx)*((xY^2)*(xd^2))))))))+((((((68*xY)*(xd*xr))+(((68*xY)*(xf*xq))+((78*xY)*(xq*(xx^3)))))+((((94*xY)*(xr*(xx^2)))+((114*xY)*(xp*(xd^2))))+(((144*xp)*(xr*xx))+((204*xd)*(xp*xq)))))+((((258*xd)*(xx*(xp^2)))+(((282*xp)*(xq*(xx^2)))+((714*xd)*(xf*(xx^2)))))+(((((-162)*xa)*(xee*(xw*(xd^3))))+(((-8)*xL)*(xa*(xee*xw))))+(((90*xa)*(xee*(xw*(xx^6))))+((94*xa)*(xee*(xw*(xf^2))))))))+(((((110*xa)*(xee*(xw*(xq^2))))+(((168*xY)*(xf*(xp*xx)))+((204*xY)*(xd*(xp*(xx^2))))))+((((258*xY)*(xd*(xq*xx)))+(((-522)*(xa*xd))*(xee*(xw*(xx^4)))))+((((-138)*(xa*xee))*(xw*(xz*(xx^2))))+((42*(xM*xa))*(xee*(xw*xx))))))+(((((132*(xa*xd))*(xee*(xw*xz)))+((160*(xa*xee))*(xp*(xr*xw))))+(((321*(xa*xee))*(xf*(xw*(xx^3))))+((534*(xa*xd))*(xee*(xw*(xp^2))))))+((((753*(xa*xee))*(xw*((xp^2)*(xx^2))))+((756*(xa*xee))*(xw*((xd^2)*(xx^2)))))+((((-618)*(xa*xd))*((xee*xf)*(xw*xx)))+((966*(xa*xee))*((xp*xq)*(xw*xx)))))))))

theorem hom91P3 {F : Type} [Field F] (ε xx xd xf xz xM xL xp xq xr xN xT xee xa xw xY : F) :
    form91P3 (ε^1*xx) (ε^2*xd) (ε^3*xf) (ε^4*xz) (ε^5*xM) (ε^6*xL) (ε^2*xp) (ε^3*xq) (ε^4*xr) (ε^5*xN) (ε^6*xT) (ε^1*xee) xa xw (ε^1*xY) = ε^7 * form91P3 xx xd xf xz xM xL xp xq xr xN xT xee xa xw xY := by
  unfold form91P3
  ring

noncomputable def form91P4 {F : Type} [Field F] (xx xd xf xz xM xL xU xp xq xr xN xT xV xee xa xw xY : F) := (((((((80*(xr^2))+(80*(xz^2)))+((525*(xx^8))+((780*(xd^4))+((-6780)*((xd^3)*(xx^2))))))+((((-3930)*(xd*(xx^6)))+(((-1080)*(xd*(xf^2)))+((-940)*(xz*(xx^4)))))+(((-760)*(xz*(xd^2)))+(((-60)*(xL*(xx^2)))+(8*(xL*(xY^2)))))))+((((8*(xU*xx))+(8*(xV*xY)))+((48*(xL*xd))+((48*(xT*xp))+(72*((xY^2)*(xf^2))))))+(((84*((xY^2)*(xd^3)))+((108*((xp^2)*(xx^4)))+(120*(xM*xf))))+((120*(xN*xq))+((208*(xz*(xp^2)))+(280*(xM*(xx^3))))))))+(((((624*(xd*(xq^2)))+(744*((xd^2)*(xp^2))))+((888*((xq^2)*(xx^2)))+((1800*((xf^2)*(xx^2)))+(2300*(xf*(xx^5))))))+(((9150*((xd^2)*(xx^4)))+((((-8480)*xd)*(xf*(xx^3)))+(((-920)*xf)*(xx*xz))))+((((-488)*xM)*(xd*xx))+(((56*xM)*(xx*(xY^2)))+((56*xf)*((xY^2)*(xx^3)))))))+(((((88*xM)*(xY*xp))+((88*xT)*(xY*xx)))+(((108*xY)*(xq*(xx^4)))+(((108*xz)*((xY^2)*(xx^2)))+((114*(xY^2))*((xd^2)*(xx^2))))))+((((116*xd)*(xz*(xY^2)))+(((208*xN)*(xY*xd))+((208*xY)*(xq*xz))))+(((272*xY)*(xf*xr))+(((296*xN)*(xY*(xx^2)))+((344*xY)*(xr*(xx^3)))))))))+(((((((440*xN)*(xp*xx))+((744*xY)*(xq*(xd^2))))+(((816*xf)*(xp*xq))+(((832*xd)*(xp*xr))+((880*xq)*(xr*xx)))))+((((1032*xp)*(xq*(xx^3)))+(((1056*xf)*(xx*(xp^2)))+((1184*xp)*(xr*(xx^2)))))+(((1392*xd)*((xp^2)*(xx^2)))+(((2550*xd)*(xz*(xx^2)))+((5820*xf)*(xx*(xd^2)))))))+((((((-540)*xa)*(xee*(xw*(xx^7))))+(((-16)*xU)*(xa*(xee*xw))))+(((368*xd)*(xf*(xx*(xY^2))))+(((372*xY)*(xd*(xp*(xx^3))))+((532*xY)*(xp*(xx*xz))))))+((((872*xY)*(xf*(xp*(xx^2))))+(((936*xY)*(xd*(xf*xp)))+((1056*xY)*(xf*(xq*xx)))))+(((1096*xY)*(xd*(xr*xx)))+(((1212*xY)*(xp*(xx*(xd^2))))+((1392*xY)*(xd*(xq*(xx^2)))))))))+((((((3288*xd)*(xp*(xq*xx)))+(((-7200)*(xa*xee))*(xw*((xd^2)*(xx^3)))))+((((-2328)*(xa*xee))*(xf*(xw*(xx^4))))+((((-2208)*(xa*xee))*(xf*(xw*(xd^2))))+(((-1424)*(xa*xee))*(xw*(xx*(xf^2)))))))+(((((-360)*(xM*xa))*(xee*(xw*(xx^2))))+(((92*(xL*xa))*(xee*(xw*xx)))+((348*(xM*xa))*(xd*(xee*xw)))))+(((436*(xN*xa))*(xee*(xp*xw)))+(((640*(xa*xee))*(xf*(xw*xz)))+((760*(xa*xee))*(xq*(xr*xw)))))))+(((((1056*(xa*xee))*(xw*(xz*(xx^3))))+(((2056*(xa*xee))*(xf*(xw*(xp^2))))+((2372*(xa*xee))*(xw*(xx*(xq^2))))))+(((2700*(xa*xee))*(xw*((xp^2)*(xx^3))))+(((3510*(xa*xee))*(xw*(xx*(xd^3))))+((3690*(xa*xd))*(xee*(xw*(xx^5)))))))+(((((-2052)*(xa*xd))*((xee*xw)*(xx*xz)))+(((3456*(xa*xee))*((xp*xr)*(xw*xx)))+((5408*(xa*xd))*((xee*xp)*(xq*xw)))))+(((6804*(xa*xd))*((xee*xf)*(xw*(xx^2))))+(((7792*(xa*xee))*((xp*xq)*(xw*(xx^2))))+((8484*(xa*xd))*((xee*xw)*(xx*(xp^2)))))))))))

theorem hom91P4 {F : Type} [Field F] (ε xx xd xf xz xM xL xU xp xq xr xN xT xV xee xa xw xY : F) :
    form91P4 (ε^1*xx) (ε^2*xd) (ε^3*xf) (ε^4*xz) (ε^5*xM) (ε^6*xL) (ε^7*xU) (ε^2*xp) (ε^3*xq) (ε^4*xr) (ε^5*xN) (ε^6*xT) (ε^7*xV) (ε^1*xee) xa xw (ε^1*xY) = ε^8 * form91P4 xx xd xf xz xM xL xU xp xq xr xN xT xV xee xa xw xY := by
  unfold form91P4
  ring

end QSR.Integration.Ord.AxisField.Lower
