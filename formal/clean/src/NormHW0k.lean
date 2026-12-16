import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

noncomputable def tailH1W0k {F : Type} [Field F] (a c l p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 t e D K1 B X1 X2 X3 X4 Z T Q : F) : F :=
  -4224*B^4*D^3*a^4*t^2 + 624*B^4*D^3*a^3*l + 1792*B^3*D^3*X1*a^4*t^2 - 864*B^3*D^3*X1*a^3*l + 432*B^3*D^3*a^3*e*p7 + 712*B^2*D^3*X1^2*a^4*t^2 + 240*B^2*D^3*X1^2*a^3*l - 216*B^2*D^3*X1*a^3*e*p7 - 2456*B^2*D^3*X2*a^4*t^2 + 384*B^2*D^3*X2*a^3*l + 126*B^2*D^3*a^6*e^2*t^6 - 164*B^2*D^3*a^5*e^2*l*t^4 - 4664*B^2*D^3*a^4*c*e^2*t^2 + 38*B^2*D^3*a^4*e^2*l^2*t^2 - 592*B^2*D^3*a^4*e^2*p6 + 248*B^2*D^3*a^4*e^2 + 604*B^2*D^3*a^3*c*e^2*l + 296*B^2*D^3*a^2*c*e^2*p8 + 5262*B^2*D^2*Z*a^4*e*t^4 - 696*B^2*D^2*Z*a^3*e*l*t^2 + 1008*B^2*D^2*Z*a^2*c*e - 30*B^2*D^2*Z*a^2*e*l^2 + 30*B^2*D*K1^2*a^3*l + 6*B^2*D*K1^2*a^3*p5 - 3*B^2*D*K1^2*a^2*c*l^2 + 192*B^2*D*K1^2*a^2*p11 - 48*B^2*D*K1^2*a^2*p14 + 48*B^2*D*K1^2*a^2*p6*p8 + 6*B^2*D*K1^2*a^2*p7^2 + 96*B^2*D*K1^2*a^2*p8 - 36*B^2*D*K1^2*c*p8^2 - 1070*B^2*D*Z^2*a^2*t^2 + 60*B^2*D*Z^2*a*l + 1664*B*D^3*X1^3*a^4*t^2 - 1584*B*D^3*X1*X2*a^4*t^2 - 384*B*D^3*X1*X2*a^3*l - 952*B*D^3*X1*a^6*e^2*t^6 + 640*B*D^3*X1*a^5*e^2*l*t^4 + 896*B*D^3*X1*a^4*c*e^2*t^2 - 128*B*D^3*X1*a^4*e^2*l^2*t^2 + 384*B*D^3*X1*a^4*e^2*p6 + 72*B*D^3*X1*a^4*e^2 - 624*B*D^3*X1*a^3*c*e^2*l - 192*B*D^3*X1*a^2*c*e^2*p8 + 72*B*D^3*X2*a^3*e*p7 + 968*B*D^3*X3*a^4*t^2 + 132*B*D^3*a^5*e^3*p7*t^4 + 264*B*D^3*a^3*c*e^3*p7 - 1318*B*D^2*T*a^4*e*t^4 + 144*B*D^2*T*a^3*e*l*t^2 + 48*B*D^2*T*a^2*c*e + 18*B*D^2*T*a^2*e*l^2 + 328*B*D^2*X1*Z*a^4*e*t^4 + 672*B*D^2*X1*Z*a^3*e*l*t^2 - 300*B*D^2*Z*a^3*e^2*p7*t^2 - 96*B*D*K1^2*X1*a^3*l - 216*B*D*K1^2*a^3*e*p10 + 72*B*D*K1^2*a^3*e*p13 - 36*B*D*K1^2*a^3*e*p6*p7 - 144*B*D*K1^2*a^3*e*p7 + 18*B*D*K1^2*a^2*c*e*l*p7 - 72*B*D*K1^2*a*c*e*p15 + 72*B*D*K1^2*a*c*e*p7*p8 + 280*B*D*T*Z*a^2*t^2 - 96*B*D*T*Z*a*l - 736*B*D*X1*Z^2*a^2*t^2 - 36*B*K1^2*Z*a*c*p7 - 1248*D^3*X1^4*a^4*t^2 + 2704*D^3*X1^2*X2*a^4*t^2 - 2064*D^3*X1^2*a^6*e^2*t^6 - 272*D^3*X1^2*a^5*e^2*l*t^4 + 1664*D^3*X1^2*a^4*c*e^2*t^2 + 120*D^3*X1^2*a^4*e^2*l^2*t^2 - 48*D^3*X1^2*a^4*e^2*p6 - 96*D^3*X1^2*a^4*e^2 + 84*D^3*X1^2*a^3*c*e^2*l + 24*D^3*X1^2*a^2*c*e^2*p8 + 144*D^3*X1*X2*a^3*e*p7 - 752*D^3*X1*X3*a^4*t^2 + 240*D^3*X1*a^5*e^3*p7*t^4 - 752*D^3*X2^2*a^4*t^2 + 596*D^3*X2*a^6*e^2*t^6 - 48*D^3*X2*a^5*e^2*l*t^4 - 1456*D^3*X2*a^4*c*e^2*t^2 - 36*D^3*X2*a^4*e^2*l^2*t^2 - 288*D^3*X2*a^4*e^2*p6 + 160*D^3*X2*a^4*e^2 + 72*D^3*X2*a^3*c*e^2*l + 144*D^3*X2*a^2*c*e^2*p8 - 48*D^3*X4*a^4*t^2 + 22*D^3*a^8*e^4*t^10 - 44*D^3*a^7*e^4*l*t^8 + 128*D^3*a^6*c*e^4*t^6 + 22*D^3*a^6*e^4*l^2*t^6 + 52*D^3*a^6*e^4*p6*t^4 - 140*D^3*a^6*e^4*t^4 - 43*D^3*a^5*c*e^4*l*t^4 + 42*D^3*a^5*e^4*l*t^2 - 14*D^3*a^5*e^4*p5*t^2 - 800*D^3*a^4*c^2*e^4*t^2 - 19*D^3*a^4*c*e^4*l^2*t^2 - 304*D^3*a^4*c*e^4*p6 - 26*D^3*a^4*c*e^4*p8*t^4 + 272*D^3*a^4*c*e^4 + 12*D^3*a^4*e^4*l^2*p6 - 6*D^3*a^4*e^4*l^2 + 6*D^3*a^4*e^4*l*p5 + 192*D^3*a^4*e^4*p11*t^2 - 48*D^3*a^4*e^4*p14*t^2 - 12*D^3*a^4*e^4*p16 + 48*D^3*a^4*e^4*p6*p8*t^2 + 6*D^3*a^4*e^4*p7^2*t^2 + 96*D^3*a^4*e^4*p8*t^2 + 64*D^3*a^3*c^2*e^4*l + 3*D^3*a^3*c*e^4*l^3 + 176*D^3*a^2*c^2*e^4*p8 - 6*D^3*a^2*c*e^4*l^2*p8 - 36*D^3*a^2*c*e^4*p8^2*t^2 + 212*D^2*Q*a^4*e*t^4 - 48*D^2*Q*a^2*c*e - 408*D^2*T*X1*a^4*e*t^4 - 48*D^2*T*X1*a^3*e*l*t^2 - 144*D^2*T*X1*a^2*c*e + 72*D^2*T*a^3*e^2*p7*t^2 + 80*D^2*X1^2*Z*a^4*e*t^4 - 240*D^2*X1^2*Z*a^3*e*l*t^2 - 24*D^2*X1^2*Z*a^2*c*e - 72*D^2*X1*Z*a^3*e^2*p7*t^2 + 752*D^2*X2*Z*a^4*e*t^4 + 48*D^2*X2*Z*a^3*e*l*t^2 + 240*D^2*X2*Z*a^2*c*e - 60*D^2*Z*a^6*e^3*t^8 + 76*D^2*Z*a^5*e^3*l*t^6 + 1594*D^2*Z*a^4*c*e^3*t^4 - 16*D^2*Z*a^4*e^3*l^2*t^4 + 256*D^2*Z*a^4*e^3*p6*t^2 - 88*D^2*Z*a^4*e^3*t^2 - 52*D^2*Z*a^3*c*e^3*l*t^2 - 120*D^2*Z*a^3*e^3*l + 24*D^2*Z*a^3*e^3*p5 + 240*D^2*Z*a^2*c^2*e^3 - 18*D^2*Z*a^2*c*e^3*l^2 - 128*D^2*Z*a^2*c*e^3*p8*t^2 + 36*D*K1^2*X1*a^3*e*p7 - 72*D*K1^2*a^4*e^2*p12 + 144*D*K1^2*a^4*e^2*p6 + 192*D*K1^2*a^4*e^2*p9 - 72*D*K1^2*a^4*e^2 - 18*D*K1^2*a^3*c*e^2*l*p6 - 6*D*K1^2*a^3*c*e^2*l - 18*D*K1^2*a^3*c*e^2*p5 - 3*D*K1^2*a^2*c^2*e^2*l^2 - 48*D*K1^2*a^2*c*e^2*p11 + 24*D*K1^2*a^2*c*e^2*p14 + 12*D*K1^2*a^2*c*e^2*p6*p8 - 30*D*K1^2*a^2*c*e^2*p7^2 - 48*D*K1^2*a^2*c*e^2*p8 + 18*D*K1^2*a*c^2*e^2*l*p8 - 164*D*Q*Z*a^2*t^2 - 188*D*T^2*a^2*t^2 + 904*D*T*X1*Z*a^2*t^2 + 36*D*T*Z*a*e*p7 - 192*D*X1^2*Z^2*a^2*t^2 - 132*D*X2*Z^2*a^2*t^2 - 972*D*Z^2*a^4*e^2*t^6 + 28*D*Z^2*a^3*e^2*l*t^4 - 596*D*Z^2*a^2*c*e^2*t^2 + 30*D*Z^2*a^2*e^2*l^2*t^2 - 12*D*Z^2*a^2*e^2*p6 - 12*D*Z^2*a^2*e^2 + 21*D*Z^2*a*c*e^2*l + 6*D*Z^2*c*e^2*p8 + 12*K1^2*Z*a^2*c*e*p6 + 6*K1^2*Z*a*c^2*e*l - 24*K1^2*Z*c^2*e*p8 + 420*Z^3*a^2*e*t^4 - 60*Z^3*a*e*l*t^2 - 6*Z^3*c*e

noncomputable def tailH2W0k {F : Type} [Field F] (a D B X1 X2 X3 X4 Z T Q N1 : F) : F :=
  672*B^4*D*Z*a^2 + 288*B^3*D*T*a^2 + 192*B^3*D*X1*Z*a^2 - 264*B^2*D*Q*a^2 - 552*B^2*D*T*X1*a^2 - 120*B^2*D*X1^2*Z*a^2 + 168*B^2*D*X2*Z*a^2 + 48*B*D*N1*a^2 + 312*B*D*Q*X1*a^2 + 168*B*D*T*X1^2*a^2 + 96*B*D*T*X2*a^2 + 144*B*D*X1*X2*Z*a^2 - 216*B*D*X3*Z*a^2 - 48*D*N1*X1*a^2 - 96*D*Q*X1^2*a^2 - 48*D*Q*X2*a^2 - 96*D*T*X1*X2*a^2 + 48*D*T*X3*a^2 + 96*D*X1*X3*Z*a^2 + 96*D*X2^2*Z*a^2 + 48*D*X4*Z*a^2

noncomputable def tailH3W0k {F : Type} [Field F] (a c l p6 p8 K1 B X1 X2 Z T Q : F) : F :=
  -24*B^2*K1*Z*a^2*p6 + 48*B^2*K1*Z*a^2 + 6*B^2*K1*Z*a*c*l + 12*B^2*K1*Z*c*p8 - 12*B*K1*T*a^2 - 72*B*K1*X1*Z*a^2 - 12*K1*Q*a^2 + 24*K1*T*X1*a^2 + 96*K1*X1^2*Z*a^2 + 48*K1*X2*Z*a^2

noncomputable def tailH4W0k {F : Type} [Field F] (Z : F) : F :=
  30*Z^3

theorem normHW0k {F : Type} [Field F] (a c l w p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 k t x d f g v p q r e s D : F) (eq : s=e*D) :
    let K1 := s*k
    let B := e*w
    let X1 := e*x
    let X2 := e^2*d
    let X3 := e^3*f
    let X4 := e^4*g
    let Z := s*v
    let T := s*e*p
    let Q := s*e^2*q
    let N1 := s*e^3*r
    let A := t^2*e^2*v
    e^2*s^3*directHW1j a c l w p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 k t x d f g v p q r =
    (-30*B^2*Z^3 + 78*B*T*Z^2 +
    e*tailH1W0k a c l p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 t e D K1 B X1 X2 X3 X4 Z T Q +
    D*tailH2W0k a D B X1 X2 X3 X4 Z T Q N1 +
    K1*tailH3W0k a c l p6 p8 K1 B X1 X2 Z T Q +
    A*tailH4W0k Z) := by
  subst s
  intro K1 B X1 X2 X3 X4 Z T Q N1 A
  unfold directHW1j K1 B X1 X2 X3 X4 Z T Q N1 A tailH1W0k tailH2W0k tailH3W0k tailH4W0k
  ring

end QSR.Integration.Ord.AxisField.Lower
