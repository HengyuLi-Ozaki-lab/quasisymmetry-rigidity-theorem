import JointCases148

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
noncomputable def dx2j {F : Type} [Field F] (p t w A X Y B E : F) : F :=
  -B*(p + 2)*(p + 4)/4 - E*(A*(96*p^3 + 704*p^2 + 1664*p + 1280) + t*(-p^2 + 2*p + 52) + w*(12*p^2 + 88*p + 128))/8 - 2*X*p + Y*(p + 3)*(2*p + 4)

noncomputable def dy2j {F : Type} [Field F] (p t w A X Y B E : F) : F :=
  B*p/4 + E*(A*(224*p^2 + 384*p - 128) - t*(p + 10) + w*(40*p + 40))/8 - 2*X - Y*(5*p + 6)

noncomputable def obs2j {F : Type} [Field F] (p t w A J X Y B E : F) : F :=
  1344*A*E*p^4 + 10944*A*E*p^3 + 43776*A*E*p^2 + 72960*A*E*p + 36864*A*E + 18*B*p^3 + 108*B*p^2 + 360*B*p - 384*E*J*p^2 - 960*E*J*p - 384*E*J - 9*E*p^3*t + 240*E*p^3*w - 90*E*p^2*t - 264*E*p^2*w - 420*E*p*t + 816*E*p*w - 480*E*t + 288*E*w - 48*X*p^2 - 144*X*p - 384*X - 144*Y*p^3 - 960*Y*p^2 - 2976*Y*p - 1536*Y

noncomputable def rOne2jO {F : Type} [Field F] (p t w A J X Y B E : F) : F :=
  -12864*A*E*p^5 - 120192*A*E*p^4 - 493440*A*E*p^3 - 1003776*A*E*p^2 - 966144*A*E*p - 353280*A*E - 168*B*p^4 - 1140*B*p^3 - 3504*B*p^2 - 3264*B*p - 672*B + 1920*E*J*p^3 + 7488*E*J*p^2 + 9216*E*J*p + 3840*E*J + 84*E*p^4*t - 2328*E*p^4*w + 978*E*p^3*t - 7776*E*p^3*w + 4560*E*p^2*t - 18912*E*p^2*w + 8304*E*p*t - 19104*E*p*w + 5136*E*t - 4800*E*w + 432*X*p^3 + 2208*X*p^2 + 5088*X*p + 3648*X + 1344*Y*p^4 + 10176*Y*p^3 + 32448*Y*p^2 + 39744*Y*p + 16512*Y

noncomputable def rTwo2jO {F : Type} [Field F] (p t w A J X Y B E : F) : F :=
  148224*A*E*p^6 + 1563648*A*E*p^5 + 7120128*A*E*p^4 + 17277696*A*E*p^3 + 23066112*A*E*p^2 + 15922176*A*E*p + 4429824*A*E + 1908*B*p^5 + 14832*B*p^4 + 49176*B*p^3 + 72768*B*p^2 + 43968*B*p + 7104*B - 13440*E*J*p^4 - 72000*E*J*p^3 - 140544*E*J*p^2 - 119040*E*J*p - 36864*E*J - 954*E*p^5*t + 27024*E*p^5*w - 12456*E*p^4*t + 159840*E*p^4*w - 63852*E*p^3*t + 446064*E*p^3*w - 151248*E*p^2*t + 641760*E*p^2*w - 165696*E*p*t + 430464*E*p*w - 67296*E*t + 100608*E*w - 4800*X*p^4 - 32256*X*p^3 - 88896*X*p^2 - 108864*X*p - 48000*X - 15264*Y*p^5 - 131712*Y*p^4 - 474048*Y*p^3 - 817536*Y*p^2 - 663936*Y*p - 203520*Y

noncomputable def rThree2jO {F : Type} [Field F] (p t w A J X Y B E : F) : F :=
  -2000256*A*E*p^7 - 23612928*A*E*p^6 - 121009920*A*E*p^5 - 343956480*A*E*p^4 - 579669504*A*E*p^3 - 575708160*A*E*p^2 - 311064576*A*E*p - 70471680*A*E - 25512*B*p^6 - 227040*B*p^5 - 855504*B*p^4 - 1636752*B*p^3 - 1597632*B*p^2 - 709248*B*p - 94080*B + 120960*E*J*p^5 + 826560*E*J*p^4 + 2213760*E*J*p^3 + 2907648*E*J*p^2 + 1875456*E*J*p + 476160*E*J + 12756*E*p^6*t - 366384*E*p^6*w + 183984*E*p^5*t - 2882976*E*p^5*w + 1055976*E*p^4*t - 9962928*E*p^4*w + 3041448*E*p^3*t - 18596064*E*p^3*w + 4645440*E*p^2*t - 19060800*E*p^2*w + 3582336*E*p*t - 9884928*E*p*w + 1094592*E*t - 1971456*E*w + 63264*X*p^5 + 518016*X*p^4 + 1745472*X*p^3 + 2942208*X*p^2 + 2436480*X*p + 785664*X + 204096*Y*p^6 + 2000064*Y*p^5 + 8282496*Y*p^4 + 17979648*Y*p^3 + 21284352*Y*p^2 + 12978432*Y*p + 3187200*Y


end QSR.Integration.Ord.AxisField.Lower
