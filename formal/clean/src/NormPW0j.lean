import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

noncomputable def mixP1W0j {F : Type} [Field F] (a c l p5 p6 p7 p8 t e s K1 B X1 X2 Z T Q : F) : F :=
  -4*B^2*K1^2*a^2*e*p6*s^2*t^2 - 4*B^2*K1^2*a^2*e*s^2*t^2 + B^2*K1^2*a*c*e*l*s^2*t^2 + 2*B^2*K1^2*c*e*p8*s^2*t^2 - 12*B^2*Z*a^2*s*t^4 + 6*B^2*a^4*e*s^2*t^8 - 8*B^2*a^3*e*l*s^2*t^6 + 28*B^2*a^2*c*e*s^2*t^4 + 2*B^2*a^2*e*l^2*s^2*t^4 + 12*B*K1^2*X1*a^2*e*s^2*t^2 - 6*B*K1^2*a*c*e^2*p7*s^2*t^2 + 2*B*T*a^2*s*t^4 - 80*B*X1*Z*a^2*s*t^4 - 34*B*X1*a^4*e*s^2*t^8 + 16*B*X1*a^3*e*l*s^2*t^6 + 32*B*X1*a^2*c*e*s^2*t^4 - 2*B*X1*a^2*e*l^2*s^2*t^4 + 6*B*Z*a*e*p7*s*t^2 + 6*B*a^3*e^2*p7*s^2*t^6 + 4*K1^2*X2*a^2*e*s^2*t^2 + 2*K1^2*a^2*c*e^3*p6*s^2*t^2 - 4*K1^2*a^2*c*e^3*s^2*t^2 + K1^2*a*c^2*e^3*l*s^2*t^2 - 4*K1^2*c^2*e^3*p8*s^2*t^2 - 4*Q*a^2*s*t^4 + 12*T*X1*a^2*s*t^4 + 44*X1^2*Z*a^2*s*t^4 + 60*X1^2*a^4*e*s^2*t^8 - 8*X1^2*a^3*e*l*s^2*t^6 - 28*X1^2*a^2*c*e*s^2*t^4 - 12*X1*a^3*e^2*p7*s^2*t^6 - 28*X2*Z*a^2*s*t^4 - 4*X2*a^4*e*s^2*t^8 + 32*X2*a^2*c*e*s^2*t^4 + 15*Z^2*a^2*e*t^4 - 2*Z^2*a*e*l*t^2 + Z^2*c*e - 3*Z*a^4*e^2*s*t^8 + 4*Z*a^3*e^2*l*s*t^6 - 38*Z*a^2*c*e^2*s*t^4 - Z*a^2*e^2*l^2*s*t^4 - 8*Z*a^2*e^2*p6*s*t^2 + 8*Z*a^2*e^2*s*t^2 + 2*Z*a*c*e^2*l*s*t^2 + 4*Z*c*e^2*p8*s*t^2 + a^6*e^3*s^2*t^12 - 2*a^5*e^3*l*s^2*t^10 + 5*a^4*c*e^3*s^2*t^8 + a^4*e^3*l^2*s^2*t^8 + 4*a^4*e^3*p6*s^2*t^6 - 8*a^4*e^3*s^2*t^6 - a^3*c*e^3*l*s^2*t^6 + 6*a^3*e^3*l*s^2*t^4 - 2*a^3*e^3*p5*s^2*t^4 + 16*a^2*c^2*e^3*s^2*t^4 - a^2*c*e^3*l^2*s^2*t^4 - 2*a^2*c*e^3*p8*s^2*t^6

noncomputable def mixP2W0j {F : Type} [Field F] (a t s B X1 X2 X3 : F) : F :=
  64*B^3*X1*a^2*s*t^4 - 56*B^2*X1^2*a^2*s*t^4 - 8*B^2*X2*a^2*s*t^4 + 8*B*X1^3*a^2*s*t^4 + 72*B*X1*X2*a^2*s*t^4 - 16*B*X3*a^2*s*t^4 - 32*X1^2*X2*a^2*s*t^4 + 16*X1*X3*a^2*s*t^4 + 16*X2^2*a^2*s*t^4

theorem mixNormPW0j {F : Type} [Field F] (a c l w p5 p6 p7 p8 k t x d f v p q e s : F) :
    let K1 := t*k
    let B := e*w
    let X1 := e*x
    let X2 := e^2*d
    let X3 := e^3*f
    let Z := t^2*e*s*v
    let T := t^2*e*s*e*p
    let Q := t^2*e*s*e^2*q
    let A := t^2*e^2*v
    t^4*e^4*s^2*directPW1i a c l w p5 p6 p7 p8 k t x d f v p q =
    (3*A*Z^2 - 2*B^2*Z^2 + 10*B*T*Z + 2*B*X1*Z^2 + 4*Q*Z + 4*T^2 - 8*T*X1*Z +
    e*mixP1W0j a c l p5 p6 p7 p8 t e s K1 B X1 X2 Z T Q +
    s*mixP2W0j a t s B X1 X2 X3) := by
  intro K1 B X1 X2 X3 Z T Q A
  unfold directPW1i K1 B X1 X2 X3 Z T Q A mixP1W0j mixP2W0j
  ring

end QSR.Integration.Ord.AxisField.Lower
