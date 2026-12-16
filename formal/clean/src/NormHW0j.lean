import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

noncomputable def mixH1W0j {F : Type} [Field F] (a c l p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 t e s K1 B X1 X2 X3 X4 Z T Q : F) : F :=
  -4224*B^4*a^4*s^3*t^8 + 624*B^4*a^3*l*s^3*t^6 + 1792*B^3*X1*a^4*s^3*t^8 - 864*B^3*X1*a^3*l*s^3*t^6 + 432*B^3*a^3*e*p7*s^3*t^6 - 24*B^2*K1^2*Z*a^2*e*p6*s^2*t^2 + 48*B^2*K1^2*Z*a^2*e*s^2*t^2 + 6*B^2*K1^2*Z*a*c*e*l*s^2*t^2 + 12*B^2*K1^2*Z*c*e*p8*s^2*t^2 + 30*B^2*K1^2*a^3*e^2*l*s^3*t^4 + 6*B^2*K1^2*a^3*e^2*p5*s^3*t^4 - 3*B^2*K1^2*a^2*c*e^2*l^2*s^3*t^4 + 192*B^2*K1^2*a^2*e^2*p11*s^3*t^4 - 48*B^2*K1^2*a^2*e^2*p14*s^3*t^4 + 48*B^2*K1^2*a^2*e^2*p6*p8*s^3*t^4 + 6*B^2*K1^2*a^2*e^2*p7^2*s^3*t^4 + 96*B^2*K1^2*a^2*e^2*p8*s^3*t^4 - 36*B^2*K1^2*c*e^2*p8^2*s^3*t^4 + 712*B^2*X1^2*a^4*s^3*t^8 + 240*B^2*X1^2*a^3*l*s^3*t^6 - 216*B^2*X1*a^3*e*p7*s^3*t^6 - 2456*B^2*X2*a^4*s^3*t^8 + 384*B^2*X2*a^3*l*s^3*t^6 - 1070*B^2*Z^2*a^2*s*t^4 + 60*B^2*Z^2*a*l*s*t^2 + 5262*B^2*Z*a^4*e*s^2*t^8 - 696*B^2*Z*a^3*e*l*s^2*t^6 + 1008*B^2*Z*a^2*c*e*s^2*t^4 - 30*B^2*Z*a^2*e*l^2*s^2*t^4 + 126*B^2*a^6*e^2*s^3*t^12 - 164*B^2*a^5*e^2*l*s^3*t^10 - 4664*B^2*a^4*c*e^2*s^3*t^8 + 38*B^2*a^4*e^2*l^2*s^3*t^8 - 592*B^2*a^4*e^2*p6*s^3*t^6 + 248*B^2*a^4*e^2*s^3*t^6 + 604*B^2*a^3*c*e^2*l*s^3*t^6 + 296*B^2*a^2*c*e^2*p8*s^3*t^6 - 12*B*K1^2*T*a^2*e*s^2*t^2 - 72*B*K1^2*X1*Z*a^2*e*s^2*t^2 - 96*B*K1^2*X1*a^3*e^2*l*s^3*t^4 - 36*B*K1^2*Z*a*c*e^2*p7*s^2*t^2 - 216*B*K1^2*a^3*e^3*p10*s^3*t^4 + 72*B*K1^2*a^3*e^3*p13*s^3*t^4 - 36*B*K1^2*a^3*e^3*p6*p7*s^3*t^4 - 144*B*K1^2*a^3*e^3*p7*s^3*t^4 + 18*B*K1^2*a^2*c*e^3*l*p7*s^3*t^4 - 72*B*K1^2*a*c*e^3*p15*s^3*t^4 + 72*B*K1^2*a*c*e^3*p7*p8*s^3*t^4 + 280*B*T*Z*a^2*s*t^4 - 96*B*T*Z*a*l*s*t^2 - 1318*B*T*a^4*e*s^2*t^8 + 144*B*T*a^3*e*l*s^2*t^6 + 48*B*T*a^2*c*e*s^2*t^4 + 18*B*T*a^2*e*l^2*s^2*t^4 + 1664*B*X1^3*a^4*s^3*t^8 - 1584*B*X1*X2*a^4*s^3*t^8 - 384*B*X1*X2*a^3*l*s^3*t^6 - 736*B*X1*Z^2*a^2*s*t^4 + 328*B*X1*Z*a^4*e*s^2*t^8 + 672*B*X1*Z*a^3*e*l*s^2*t^6 - 952*B*X1*a^6*e^2*s^3*t^12 + 640*B*X1*a^5*e^2*l*s^3*t^10 + 896*B*X1*a^4*c*e^2*s^3*t^8 - 128*B*X1*a^4*e^2*l^2*s^3*t^8 + 384*B*X1*a^4*e^2*p6*s^3*t^6 + 72*B*X1*a^4*e^2*s^3*t^6 - 624*B*X1*a^3*c*e^2*l*s^3*t^6 - 192*B*X1*a^2*c*e^2*p8*s^3*t^6 + 72*B*X2*a^3*e*p7*s^3*t^6 + 968*B*X3*a^4*s^3*t^8 - 300*B*Z*a^3*e^2*p7*s^2*t^6 + 132*B*a^5*e^3*p7*s^3*t^10 + 264*B*a^3*c*e^3*p7*s^3*t^6 - 12*K1^2*Q*a^2*e*s^2*t^2 + 24*K1^2*T*X1*a^2*e*s^2*t^2 + 96*K1^2*X1^2*Z*a^2*e*s^2*t^2 + 36*K1^2*X1*a^3*e^3*p7*s^3*t^4 + 48*K1^2*X2*Z*a^2*e*s^2*t^2 + 12*K1^2*Z*a^2*c*e^3*p6*s^2*t^2 + 6*K1^2*Z*a*c^2*e^3*l*s^2*t^2 - 24*K1^2*Z*c^2*e^3*p8*s^2*t^2 - 72*K1^2*a^4*e^4*p12*s^3*t^4 + 144*K1^2*a^4*e^4*p6*s^3*t^4 + 192*K1^2*a^4*e^4*p9*s^3*t^4 - 72*K1^2*a^4*e^4*s^3*t^4 - 18*K1^2*a^3*c*e^4*l*p6*s^3*t^4 - 6*K1^2*a^3*c*e^4*l*s^3*t^4 - 18*K1^2*a^3*c*e^4*p5*s^3*t^4 - 3*K1^2*a^2*c^2*e^4*l^2*s^3*t^4 - 48*K1^2*a^2*c*e^4*p11*s^3*t^4 + 24*K1^2*a^2*c*e^4*p14*s^3*t^4 + 12*K1^2*a^2*c*e^4*p6*p8*s^3*t^4 - 30*K1^2*a^2*c*e^4*p7^2*s^3*t^4 - 48*K1^2*a^2*c*e^4*p8*s^3*t^4 + 18*K1^2*a*c^2*e^4*l*p8*s^3*t^4 - 164*Q*Z*a^2*s*t^4 + 212*Q*a^4*e*s^2*t^8 - 48*Q*a^2*c*e*s^2*t^4 - 188*T^2*a^2*s*t^4 + 904*T*X1*Z*a^2*s*t^4 - 408*T*X1*a^4*e*s^2*t^8 - 48*T*X1*a^3*e*l*s^2*t^6 - 144*T*X1*a^2*c*e*s^2*t^4 + 36*T*Z*a*e*p7*s*t^2 + 72*T*a^3*e^2*p7*s^2*t^6 - 1248*X1^4*a^4*s^3*t^8 + 2704*X1^2*X2*a^4*s^3*t^8 - 192*X1^2*Z^2*a^2*s*t^4 + 80*X1^2*Z*a^4*e*s^2*t^8 - 240*X1^2*Z*a^3*e*l*s^2*t^6 - 24*X1^2*Z*a^2*c*e*s^2*t^4 - 2064*X1^2*a^6*e^2*s^3*t^12 - 272*X1^2*a^5*e^2*l*s^3*t^10 + 1664*X1^2*a^4*c*e^2*s^3*t^8 + 120*X1^2*a^4*e^2*l^2*s^3*t^8 - 48*X1^2*a^4*e^2*p6*s^3*t^6 - 96*X1^2*a^4*e^2*s^3*t^6 + 84*X1^2*a^3*c*e^2*l*s^3*t^6 + 24*X1^2*a^2*c*e^2*p8*s^3*t^6 + 144*X1*X2*a^3*e*p7*s^3*t^6 - 752*X1*X3*a^4*s^3*t^8 - 72*X1*Z*a^3*e^2*p7*s^2*t^6 + 240*X1*a^5*e^3*p7*s^3*t^10 - 752*X2^2*a^4*s^3*t^8 - 132*X2*Z^2*a^2*s*t^4 + 752*X2*Z*a^4*e*s^2*t^8 + 48*X2*Z*a^3*e*l*s^2*t^6 + 240*X2*Z*a^2*c*e*s^2*t^4 + 596*X2*a^6*e^2*s^3*t^12 - 48*X2*a^5*e^2*l*s^3*t^10 - 1456*X2*a^4*c*e^2*s^3*t^8 - 36*X2*a^4*e^2*l^2*s^3*t^8 - 288*X2*a^4*e^2*p6*s^3*t^6 + 160*X2*a^4*e^2*s^3*t^6 + 72*X2*a^3*c*e^2*l*s^3*t^6 + 144*X2*a^2*c*e^2*p8*s^3*t^6 - 48*X4*a^4*s^3*t^8 + 420*Z^3*a^2*e*t^4 - 60*Z^3*a*e*l*t^2 - 6*Z^3*c*e - 972*Z^2*a^4*e^2*s*t^8 + 28*Z^2*a^3*e^2*l*s*t^6 - 596*Z^2*a^2*c*e^2*s*t^4 + 30*Z^2*a^2*e^2*l^2*s*t^4 - 12*Z^2*a^2*e^2*p6*s*t^2 - 12*Z^2*a^2*e^2*s*t^2 + 21*Z^2*a*c*e^2*l*s*t^2 + 6*Z^2*c*e^2*p8*s*t^2 - 60*Z*a^6*e^3*s^2*t^12 + 76*Z*a^5*e^3*l*s^2*t^10 + 1594*Z*a^4*c*e^3*s^2*t^8 - 16*Z*a^4*e^3*l^2*s^2*t^8 + 256*Z*a^4*e^3*p6*s^2*t^6 - 88*Z*a^4*e^3*s^2*t^6 - 52*Z*a^3*c*e^3*l*s^2*t^6 - 120*Z*a^3*e^3*l*s^2*t^4 + 24*Z*a^3*e^3*p5*s^2*t^4 + 240*Z*a^2*c^2*e^3*s^2*t^4 - 18*Z*a^2*c*e^3*l^2*s^2*t^4 - 128*Z*a^2*c*e^3*p8*s^2*t^6 + 22*a^8*e^4*s^3*t^16 - 44*a^7*e^4*l*s^3*t^14 + 128*a^6*c*e^4*s^3*t^12 + 22*a^6*e^4*l^2*s^3*t^12 + 52*a^6*e^4*p6*s^3*t^10 - 140*a^6*e^4*s^3*t^10 - 43*a^5*c*e^4*l*s^3*t^10 + 42*a^5*e^4*l*s^3*t^8 - 14*a^5*e^4*p5*s^3*t^8 - 800*a^4*c^2*e^4*s^3*t^8 - 19*a^4*c*e^4*l^2*s^3*t^8 - 304*a^4*c*e^4*p6*s^3*t^6 - 26*a^4*c*e^4*p8*s^3*t^10 + 272*a^4*c*e^4*s^3*t^6 + 12*a^4*e^4*l^2*p6*s^3*t^6 - 6*a^4*e^4*l^2*s^3*t^6 + 6*a^4*e^4*l*p5*s^3*t^6 + 192*a^4*e^4*p11*s^3*t^8 - 48*a^4*e^4*p14*s^3*t^8 - 12*a^4*e^4*p16*s^3*t^6 + 48*a^4*e^4*p6*p8*s^3*t^8 + 6*a^4*e^4*p7^2*s^3*t^8 + 96*a^4*e^4*p8*s^3*t^8 + 64*a^3*c^2*e^4*l*s^3*t^6 + 3*a^3*c*e^4*l^3*s^3*t^6 + 176*a^2*c^2*e^4*p8*s^3*t^6 - 6*a^2*c*e^4*l^2*p8*s^3*t^6 - 36*a^2*c*e^4*p8^2*s^3*t^8

noncomputable def mixH2W0j {F : Type} [Field F] (a t s B X1 X2 X3 X4 Z T Q N1 : F) : F :=
  672*B^4*Z*a^2*s*t^4 + 288*B^3*T*a^2*s*t^4 + 192*B^3*X1*Z*a^2*s*t^4 - 264*B^2*Q*a^2*s*t^4 - 552*B^2*T*X1*a^2*s*t^4 - 120*B^2*X1^2*Z*a^2*s*t^4 + 168*B^2*X2*Z*a^2*s*t^4 + 48*B*N1*a^2*s*t^4 + 312*B*Q*X1*a^2*s*t^4 + 168*B*T*X1^2*a^2*s*t^4 + 96*B*T*X2*a^2*s*t^4 + 144*B*X1*X2*Z*a^2*s*t^4 - 216*B*X3*Z*a^2*s*t^4 - 48*N1*X1*a^2*s*t^4 - 96*Q*X1^2*a^2*s*t^4 - 48*Q*X2*a^2*s*t^4 - 96*T*X1*X2*a^2*s*t^4 + 48*T*X3*a^2*s*t^4 + 96*X1*X3*Z*a^2*s*t^4 + 96*X2^2*Z*a^2*s*t^4 + 48*X4*Z*a^2*s*t^4

theorem mixNormHW0j {F : Type} [Field F] (a c l w p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 k t x d f g v p q r e s : F) :
    let K1 := t*k
    let B := e*w
    let X1 := e*x
    let X2 := e^2*d
    let X3 := e^3*f
    let X4 := e^4*g
    let Z := t^2*e*s*v
    let T := t^2*e*s*e*p
    let Q := t^2*e*s*e^2*q
    let N1 := t^2*e*s*e^3*r
    let A := t^2*e^2*v
    t^6*e^5*s^3*directHW1j a c l w p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 k t x d f g v p q r =
    (30*A*Z^3 - 30*B^2*Z^3 + 78*B*T*Z^2 +
    e*mixH1W0j a c l p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 t e s K1 B X1 X2 X3 X4 Z T Q +
    s*mixH2W0j a t s B X1 X2 X3 X4 Z T Q N1) := by
  intro K1 B X1 X2 X3 X4 Z T Q N1 A
  unfold directHW1j K1 B X1 X2 X3 X4 Z T Q N1 A mixH1W0j mixH2W0j
  ring

end QSR.Integration.Ord.AxisField.Lower
