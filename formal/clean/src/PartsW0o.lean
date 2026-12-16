import ClockN1q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

noncomputable def hTailW0o {F : Type} [Field F] (a c l w p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 t v e J U L T Q : F) : F :=
  -72*J*a^4*p12 + 144*J*a^4*p6 + 192*J*a^4*p9 - 72*J*a^4 - 18*J*a^3*c*l*p6 - 6*J*a^3*c*l - 18*J*a^3*c*p5 + 30*J*a^3*l*w^2 - 216*J*a^3*p10*w + 72*J*a^3*p13*w + 6*J*a^3*p5*w^2 - 36*J*a^3*p6*p7*w - 144*J*a^3*p7*w - 3*J*a^2*c^2*l^2 - 3*J*a^2*c*l^2*w^2 + 18*J*a^2*c*l*p7*w - 48*J*a^2*c*p11 + 24*J*a^2*c*p14 + 12*J*a^2*c*p6*p8 + 12*J*a^2*c*p6*v - 30*J*a^2*c*p7^2 - 48*J*a^2*c*p8 + 192*J*a^2*p11*w^2 - 48*J*a^2*p14*w^2 + 48*J*a^2*p6*p8*w^2 - 24*J*a^2*p6*v*w^2 + 6*J*a^2*p7^2*w^2 + 96*J*a^2*p8*w^2 + 48*J*a^2*v*w^2 + 18*J*a*c^2*l*p8 + 6*J*a*c^2*l*v + 6*J*a*c*l*v*w^2 - 72*J*a*c*p15*w + 72*J*a*c*p7*p8*w - 36*J*a*c*p7*v*w - 24*J*c^2*p8*v - 36*J*c*p8^2*w^2 + 12*J*c*p8*v*w^2 + 596*L*a^6*t^6 - 48*L*a^5*l*t^4 - 1456*L*a^4*c*t^2 - 36*L*a^4*l^2*t^2 - 288*L*a^4*p6 + 752*L*a^4*t^4*v - 2456*L*a^4*t^2*w^2 + 160*L*a^4 + 72*L*a^3*c*l + 48*L*a^3*l*t^2*v + 384*L*a^3*l*w^2 + 72*L*a^3*p7*w + 144*L*a^2*c*p8 + 240*L*a^2*c*v - 132*L*a^2*t^2*v^2 + 168*L*a^2*v*w^2 + 212*Q*a^4*t^4 - 48*Q*a^2*c - 164*Q*a^2*t^2*v - 264*Q*a^2*w^2 - 188*T^2*a^2*t^2 - 408*T*U*a^4*t^4 - 48*T*U*a^3*l*t^2 - 144*T*U*a^2*c + 904*T*U*a^2*t^2*v - 552*T*U*a^2*w^2 - 1318*T*a^4*e*t^4*w + 144*T*a^3*e*l*t^2*w + 72*T*a^3*e*p7*t^2 + 48*T*a^2*c*e*w + 18*T*a^2*e*l^2*w + 280*T*a^2*e*t^2*v*w + 288*T*a^2*e*w^3 - 96*T*a*e*l*v*w + 36*T*a*e*p7*v + 78*T*e*v^2*w - 2064*U^2*a^6*t^6 - 272*U^2*a^5*l*t^4 + 1664*U^2*a^4*c*t^2 + 120*U^2*a^4*l^2*t^2 - 48*U^2*a^4*p6 + 80*U^2*a^4*t^4*v + 712*U^2*a^4*t^2*w^2 - 96*U^2*a^4 + 84*U^2*a^3*c*l - 240*U^2*a^3*l*t^2*v + 240*U^2*a^3*l*w^2 + 24*U^2*a^2*c*p8 - 24*U^2*a^2*c*v - 192*U^2*a^2*t^2*v^2 - 120*U^2*a^2*v*w^2 - 952*U*a^6*e*t^6*w + 640*U*a^5*e*l*t^4*w + 240*U*a^5*e*p7*t^4 + 896*U*a^4*c*e*t^2*w - 128*U*a^4*e*l^2*t^2*w + 384*U*a^4*e*p6*w + 328*U*a^4*e*t^4*v*w + 1792*U*a^4*e*t^2*w^3 + 72*U*a^4*e*w - 624*U*a^3*c*e*l*w + 672*U*a^3*e*l*t^2*v*w - 864*U*a^3*e*l*w^3 - 72*U*a^3*e*p7*t^2*v - 216*U*a^3*e*p7*w^2 - 192*U*a^2*c*e*p8*w - 736*U*a^2*e*t^2*v^2*w + 192*U*a^2*e*v*w^3 + 22*a^8*e^2*t^10 - 44*a^7*e^2*l*t^8 + 128*a^6*c*e^2*t^6 + 22*a^6*e^2*l^2*t^6 + 52*a^6*e^2*p6*t^4 - 60*a^6*e^2*t^8*v + 126*a^6*e^2*t^6*w^2 - 140*a^6*e^2*t^4 - 43*a^5*c*e^2*l*t^4 + 76*a^5*e^2*l*t^6*v - 164*a^5*e^2*l*t^4*w^2 + 42*a^5*e^2*l*t^2 - 14*a^5*e^2*p5*t^2 + 132*a^5*e^2*p7*t^4*w - 800*a^4*c^2*e^2*t^2 - 19*a^4*c*e^2*l^2*t^2 - 304*a^4*c*e^2*p6 - 26*a^4*c*e^2*p8*t^4 + 1594*a^4*c*e^2*t^4*v - 4664*a^4*c*e^2*t^2*w^2 + 272*a^4*c*e^2 + 12*a^4*e^2*l^2*p6 - 16*a^4*e^2*l^2*t^4*v + 38*a^4*e^2*l^2*t^2*w^2 - 6*a^4*e^2*l^2 + 6*a^4*e^2*l*p5 + 192*a^4*e^2*p11*t^2 - 48*a^4*e^2*p14*t^2 - 12*a^4*e^2*p16 + 48*a^4*e^2*p6*p8*t^2 + 256*a^4*e^2*p6*t^2*v - 592*a^4*e^2*p6*w^2 + 6*a^4*e^2*p7^2*t^2 + 96*a^4*e^2*p8*t^2 - 972*a^4*e^2*t^6*v^2 + 5262*a^4*e^2*t^4*v*w^2 - 88*a^4*e^2*t^2*v - 4224*a^4*e^2*t^2*w^4 + 248*a^4*e^2*w^2 + 64*a^3*c^2*e^2*l + 3*a^3*c*e^2*l^3 - 52*a^3*c*e^2*l*t^2*v + 604*a^3*c*e^2*l*w^2 + 264*a^3*c*e^2*p7*w + 28*a^3*e^2*l*t^4*v^2 - 696*a^3*e^2*l*t^2*v*w^2 - 120*a^3*e^2*l*v + 624*a^3*e^2*l*w^4 + 24*a^3*e^2*p5*v - 300*a^3*e^2*p7*t^2*v*w + 432*a^3*e^2*p7*w^3 + 176*a^2*c^2*e^2*p8 + 240*a^2*c^2*e^2*v - 6*a^2*c*e^2*l^2*p8 - 18*a^2*c*e^2*l^2*v - 36*a^2*c*e^2*p8^2*t^2 - 128*a^2*c*e^2*p8*t^2*v + 296*a^2*c*e^2*p8*w^2 - 596*a^2*c*e^2*t^2*v^2 + 1008*a^2*c*e^2*v*w^2 + 30*a^2*e^2*l^2*t^2*v^2 - 30*a^2*e^2*l^2*v*w^2 - 12*a^2*e^2*p6*v^2 + 420*a^2*e^2*t^4*v^3 - 1070*a^2*e^2*t^2*v^2*w^2 - 12*a^2*e^2*v^2 + 672*a^2*e^2*v*w^4 + 21*a*c*e^2*l*v^2 - 60*a*e^2*l*t^2*v^3 + 60*a*e^2*l*v^2*w^2 + 6*c*e^2*p8*v^2 - 6*c*e^2*v^3 + 30*e^2*t^2*v^4 - 30*e^2*v^3*w^2

noncomputable def hLowW0o {F : Type} [Field F] (a l w p7 v e H b X Y Z : F) : F :=
  -752*H^2*X^2*a^4*e^2 - 1584*H^2*X*a^4*e^2*w + 1200*H^2*X*a^4*e + 968*H^2*Y*a^4*e^2*w - 752*H^2*Y*a^4*e - 48*H^2*Z*a^4*e + 2016*H^2*a^4*e*w - 1088*H^2*a^4 + 96*X^2*a^2*v - 384*X*a^3*l*w + 144*X*a^3*p7 + 48*X*a^2*b*v + 144*X*a^2*v*w - 216*Y*a^2*v*w - 96*a^3*b*l*w + 36*a^3*b*p7 - 72*a^2*b*v*w

noncomputable def hPW0o {F : Type} [Field F] (a w e b X Y : F) : F :=
  96*X*a^2*e*w - 96*X*a^2 + 48*Y*a^2 - 12*a^2*b*e*w + 24*a^2*b + 312*a^2*w

noncomputable def hQW0o {F : Type} [Field F] (a w b X : F) : F :=
  -48*X*a^2 - 12*a^2*b + 312*a^2*w

noncomputable def hNW0o {F : Type} [Field F] (a w : F) : F :=
  48*a^2*w

end QSR.Integration.Ord.AxisField.Lower
