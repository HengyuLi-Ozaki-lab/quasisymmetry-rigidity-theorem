import DirectW1i
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
noncomputable def tailPW1i {L : Type} [Field L] (a c l w p5 p6 p7 p8 t ep gs D B1 Z E F H T Q M : L) :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((12*(B1^2))*H)*(a^2))*w)+(((((2*(B1^2))*(a^2))*c)*ep)*p6))-((((4*(B1^2))*(a^2))*c)*ep))-(((((4*(B1^2))*(a^2))*ep)*p6)*(w^2)))-((((4*(B1^2))*(a^2))*ep)*(w^2)))+(((((B1^2)*a)*(c^2))*ep)*l))+((((((B1^2)*a)*c)*ep)*l)*(w^2)))-((((((6*(B1^2))*a)*c)*ep)*p7)*w))-((((4*(B1^2))*(c^2))*ep)*p8))+(((((2*(B1^2))*c)*ep)*p8)*(w^2)))+(((((72*(D^2))*E)*H)*(a^2))*w))-(((((4*(D^2))*E)*(a^4))*ep)*(t^4)))+(((((32*(D^2))*E)*(a^2))*c)*ep))-(((((8*(D^2))*E)*(a^2))*ep)*(w^2)))-((((16*(D^2))*F)*(a^2))*w))+((((8*(D^2))*(H^3))*(a^2))*w))+(((((60*(D^2))*(H^2))*(a^4))*ep)*(t^4)))-((((((8*(D^2))*(H^2))*(a^3))*ep)*l)*(t^2)))-(((((28*(D^2))*(H^2))*(a^2))*c)*ep))-(((((56*(D^2))*(H^2))*(a^2))*ep)*(w^2)))-(((((28*D)*E)*Z)*(a^2))*(t^2)))+(((((44*D)*(H^2))*Z)*(a^2))*(t^2)))+(((((12*D)*H)*T)*(a^2))*(t^2)))-((((4*D)*Q)*(a^2))*(t^2)))+(((2*H)*(Z^2))*w))-((((((80*H)*Z)*(a^2))*gs)*(t^2))*w))-(((((34*H)*(a^4))*(gs^2))*(t^4))*w))+((((((16*H)*(a^3))*(gs^2))*l)*(t^2))*w))-(((((12*H)*(a^3))*(gs^2))*p7)*(t^2)))+(((((32*H)*(a^2))*c)*(gs^2))*w))-(((((2*H)*(a^2))*(gs^2))*(l^2))*w))+((((64*H)*(a^2))*(gs^2))*(w^3)))+((3*M)*(Z^2)))+(((10*T)*Z)*w))+(((((2*T)*(a^2))*gs)*(t^2))*w))+((((15*(Z^2))*(a^2))*ep)*(t^4)))-(((((2*(Z^2))*a)*ep)*l)*(t^2)))+(((Z^2)*c)*ep))-(((2*(Z^2))*ep)*(w^2)))-(((((3*Z)*(a^4))*ep)*gs)*(t^6)))+((((((4*Z)*(a^3))*ep)*gs)*l)*(t^4)))-((((((38*Z)*(a^2))*c)*ep)*gs)*(t^2)))-(((((Z*(a^2))*ep)*gs)*(l^2))*(t^2)))-(((((8*Z)*(a^2))*ep)*gs)*p6))-((((((12*Z)*(a^2))*ep)*gs)*(t^2))*(w^2)))+((((8*Z)*(a^2))*ep)*gs))+((((((2*Z)*a)*c)*ep)*gs)*l))+((((((6*Z)*a)*ep)*gs)*p7)*w))+(((((4*Z)*c)*ep)*gs)*p8))+((((a^6)*ep)*(gs^2))*(t^8)))-(((((2*(a^5))*ep)*(gs^2))*l)*(t^6)))+(((((5*(a^4))*c)*ep)*(gs^2))*(t^4)))+(((((a^4)*ep)*(gs^2))*(l^2))*(t^4)))+(((((4*(a^4))*ep)*(gs^2))*p6)*(t^2)))+(((((6*(a^4))*ep)*(gs^2))*(t^4))*(w^2)))-((((8*(a^4))*ep)*(gs^2))*(t^2)))-((((((a^3)*c)*ep)*(gs^2))*l)*(t^2)))-((((((8*(a^3))*ep)*(gs^2))*l)*(t^2))*(w^2)))+((((6*(a^3))*ep)*(gs^2))*l))-((((2*(a^3))*ep)*(gs^2))*p5))+((((((6*(a^3))*ep)*(gs^2))*p7)*(t^2))*w))+((((16*(a^2))*(c^2))*ep)*(gs^2)))-(((((a^2)*c)*ep)*(gs^2))*(l^2)))-((((((2*(a^2))*c)*ep)*(gs^2))*p8)*(t^2)))+(((((28*(a^2))*c)*ep)*(gs^2))*(w^2)))+(((((2*(a^2))*ep)*(gs^2))*(l^2))*(w^2)))
theorem normPW1i {L : Type} [Field L] (a c l w p5 p6 p7 p8 k t x d f v p q ep D : L) :
    let gs := D*ep
    let B1 := gs*k
    let Z := gs*v
    let E := ep^2*d
    let F := ep^3*f
    let H := ep*x
    let T := gs*ep*p
    let Q := gs*ep^2*q
    let M := ep*v*t^2
    gs^2*ep^2*directPW1i a c l w p5 p6 p7 p8 k t x d f v p q =
    (4*T^2-8*T*Z*H+4*Q*Z+16*D^2*a^2*(E^2-2*E*H^2+F*H)+4*a^2*E*B1^2)+
    ep*tailPW1i a c l w p5 p6 p7 p8 t ep gs D B1 Z E F H T Q M := by
  intro gs B1 Z E F H T Q M
  unfold directPW1i tailPW1i B1 Z E F H T Q M gs
  ring

end QSR.Integration.Ord.AxisField.Lower