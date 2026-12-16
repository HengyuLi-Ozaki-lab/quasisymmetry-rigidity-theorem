import Assembly62
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16000000
set_option maxRecDepth 9000
noncomputable def limit63_2 {F : Type} [Field F] (ra rb rl rz rk2 rj2 rj3 rk3 rk4 rj4 rk5 rj5 rk6 rj6 rk7 : F) : F :=
  (((((5760000*ra*rz^6+576000*rb*rz^6+645120*rl*rz^6+(-(23256576*ra*rk2*rz^5))+(-(3586560*rb*rk2*rz^5))+(-(3326400*rl*rk2*rz^5))+31565824*ra*rk2^2*rz^4+8001792*rb*rk2^2*rz^4+6039360*rl*rk2^2*rz^4+(-(16461760*ra*rk2^3*rz^3))+(-(7585920*rb*rk2^3*rz^3))+(-(4542720*rl*rk2^3*rz^3))+2727616*ra*rk2^4*rz^2)+
    (2740608*rb*rk2^4*rz^2+1254144*rl*rk2^4*rz^2+(-(61248*ra*rk2^5*rz))+(-(225792*rb*rk2^5*rz))+(-(73728*rl*rk2^5*rz))+4964352*ra*rk3*rz^4+1046016*rb*rk3*rz^4+838080*rl*rk3*rz^4+(-(10782016*ra*rk2*rk3*rz^3))+(-(3892608*rb*rk2*rk3*rz^3))+(-(2521920*rl*rk2*rk3*rz^3))+5781632*ra*rk2^2*rk3*rz^2+4142208*rb*rk2^2*rk3*rz^2+2100096*rl*rk2^2*rk3*rz^2))+
    (((-(582240*ra*rk2^3*rk3*rz))+(-(1144320*rb*rk2^3*rk3*rz))+(-(428832*rl*rk2^3*rk3*rz))+22272*rb*rk2^4*rk3+4032*rl*rk2^4*rk3+817984*ra*rk3^2*rz^2+416640*rb*rk3^2*rz^2+232512*rl*rk3^2*rz^2+(-(479520*ra*rk2*rk3^2*rz))+(-(578688*rb*rk2*rk3^2*rz))+(-(244512*rl*rk2*rk3^2*rz))+8640*ra*rk2^2*rk3^2+77952*rb*rk2^2*rk3^2)+
    (21888*rl*rk2^2*rk3^2+4320*ra*rk3^3+14208*rb*rk3^3+4896*rl*rk3^3+(-(758784*ra*rk4*rz^3))+(-(184896*rb*rk4*rz^3))+(-(139680*rl*rk4*rz^3))+1307968*ra*rk2*rk4*rz^2+550272*rb*rk2*rk4*rz^2+336768*rl*rk2*rk4*rz^2+(-(454272*ra*rk2^2*rk4*rz))+(-(399552*rb*rk2^2*rk4*rz))+(-(187872*rl*rk2^2*rk4*rz))+16320*ra*rk2^3*rk4)))+
    (((42240*rb*rk2^3*rk4+14400*rl*rk2^3*rk4+(-(168768*ra*rk3*rk4*rz))+(-(100032*rb*rk3*rk4*rz))+(-(50688*rl*rk3*rk4*rz))+41760*ra*rk2*rk3*rk4+65664*rb*rk2*rk3*rk4+25056*rl*rk2*rk3*rk4+5600*ra*rk4^2+3840*rb*rk4^2+1632*rl*rk4^2+89984*ra*rk5*rz^2+22848*rb*rk5*rz^2)+
    (17760*rl*rk5*rz^2+(-(115296*ra*rk2*rk5*rz))+(-(54720*rb*rk2*rk5*rz))+(-(32160*rl*rk2*rk5*rz))+20544*ra*rk2^2*rk5+22080*rb*rk2^2*rk5+9504*rl*rk2^2*rk5+9728*ra*rk3*rk5+6912*rb*rk3*rk5+3072*rl*rk3*rk5+(-(7680*ra*rk6*rz))+(-(2496*rb*rk6*rz))+(-(1728*rl*rk6*rz))+5536*ra*rk2*rk6))+
    ((3840*rb*rk2*rk6+1824*rl*rk2*rk6)+
    ((43616*ra*rj2^2*rz^4+6144*rb*rj2^2*rz^4+5760*rl*rj2^2*rz^4+(-(162928*ra*rk2*rj2^2*rz^3))+211872*rb*rk2*rj2^2*rz^3+(-(480*rl*rk2*rj2^2*rz^3))+248432*ra*rk2^2*rj2^2*rz^2+412992*rb*rk2^2*rj2^2*rz^2+155616*rl*rk2^2*rj2^2*rz^2+177120*ra*rk2^3*rj2^2*rz+25056*rb*rk2^3*rj2^2*rz)+
    (8928*rl*rk2^3*rj2^2*rz+63984*ra*rk3*rj2^2*rz^2+94944*rb*rk3*rj2^2*rz^2+37440*rl*rk3*rj2^2*rz^2+226720*ra*rk2*rk3*rj2^2*rz+35616*rb*rk2*rk3*rj2^2*rz+11184*rl*rk2*rk3*rj2^2*rz+(-(10080*ra*rk2^2*rk3*rj2^2))+6240*rb*rk2^2*rk3*rj2^2+1008*rl*rk2^2*rk3*rj2^2+(-(3120*ra*rk3^2*rj2^2))+3360*rb*rk3^2*rj2^2+1008*rl*rk3^2*rj2^2+13216*ra*rk4*rj2^2*rz)))))+
    ((((3120*rb*rk4*rj2^2*rz+624*rl*rk4*rj2^2*rz+(-(3296*ra*rk2*rk4*rj2^2))+4800*rb*rk2*rk4*rj2^2+1680*rl*rk2*rk4*rj2^2+128*ra*rk5*rj2^2+720*rb*rk5*rj2^2+336*rl*rk5*rj2^2+61856*ra*rj2^4*rz^2)+
    (16512*rb*rj2^4*rz^2+7848*rl*rj2^4*rz^2+23592*ra*rk2*rj2^4*rz+7416*rb*rk2*rj2^4*rz+2520*rl*rk2*rj2^4*rz+(-(1656*ra*rk3*rj2^4))+168*rb*rk3*rj2^4))+
    (((-(57120*ra*rj2*rj3*rz^3))+55008*rb*rj2*rj3*rz^3+1440*rl*rj2*rj3*rz^3+210576*ra*rk2*rj2*rj3*rz^2+356256*rb*rk2*rj2*rj3*rz^2+110880*rl*rk2*rj2*rj3*rz^2+368112*ra*rk2^2*rj2*rj3*rz+137952*rb*rk2^2*rj2*rj3*rz+55800*rl*rk2^2*rj2*rj3*rz+576*ra*rk2^3*rj2*rj3)+
    ((4896*rb*rk2^3*rj2*rj3+1008*rl*rk2^3*rj2*rj3+96288*ra*rk3*rj2*rj3*rz+42048*rb*rk3*rj2*rj3*rz+16848*rl*rk3*rj2*rj3*rz+4920*ra*rk2*rk3*rj2*rj3+14400*rb*rk2*rk3*rj2*rj3+4320*rl*rk2*rk3*rj2*rj3+264*ra*rk4*rj2*rj3+2304*rb*rk4*rj2*rj3+936*rl*rk4*rj2*rj3)+
    (42228*ra*rj2^3*rj3*rz+11592*rb*rj2^3*rj3*rz+5652*rl*rj2^3*rj3*rz+(-(720*ra*rk2*rj2^3*rj3))+1224*rb*rk2*rj2^3*rj3+252*rl*rk2*rj2^3*rj3+12096*ra*rj3^2*rz^2+26496*rb*rj3^2*rz^2+7200*rl*rj3^2*rz^2+91056*ra*rk2*rj3^2*rz+46080*rb*rk2*rj3^2*rz+18504*rl*rk2*rj3^2*rz))))+
    (((6552*ra*rk2^2*rj3^2+6336*rb*rk2^2*rj3^2+2448*rl*rk2^2*rj3^2+1896*ra*rk3*rj3^2+2880*rb*rk3*rj3^2+1224*rl*rk3*rj3^2+3384*ra*rj2^2*rj3^2+1152*rb*rj2^2*rj3^2+576*rl*rj2^2*rj3^2)+
    (16624*ra*rj2*rj4*rz^2+35328*rb*rj2*rj4*rz^2+9600*rl*rj2*rj4*rz^2+126472*ra*rk2*rj2*rj4*rz+61440*rb*rk2*rj2*rj4*rz+24672*rl*rk2*rj2*rj4*rz+18016*ra*rk2^2*rj2*rj4+8448*rb*rk2^2*rj2*rj4+3264*rl*rk2^2*rj2*rj4+7400*ra*rk3*rj2*rj4))+
    ((3840*rb*rk3*rj2*rj4+1632*rl*rk3*rj2*rj4+2516*ra*rj2^3*rj4+672*rb*rj2^3*rj4+336*rl*rj2^3*rj4+23416*ra*rj3*rj4*rz+11520*rb*rj3*rj4*rz+4560*rl*rj3*rj4*rz+12880*ra*rk2*rj3*rj4+6720*rb*rk2*rj3*rj4+3120*rl*rk2*rj3*rj4+1288*ra*rj4^2)+
    ((480*rb*rj4^2+240*rl*rj4^2+12560*ra*rj2*rj5*rz+5760*rb*rj2*rj5*rz+2280*rl*rj2*rj5*rz+10928*ra*rk2*rj2*rj5+3360*rb*rk2*rj2*rj5+1560*rl*rk2*rj2*rj5+2352*ra*rj3*rj5)+
    (720*rb*rj3*rj5+360*rl*rj3*rj5+1320*ra*rj2*rj6+288*rb*rj2*rj6+144*rl*rj2*rj6+352*ra*rk7+192*rb*rk7+96*rl*rk7))))))


end QSR.Integration.Ord.AxisField.Fast
