import OffsetW1j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
noncomputable def restPW1j0 {R : Type} [Field R] (a c l w p5 p6 p7 p8 t C e Hh : R) :=
  -C*Hh*a^2*e*l^2*t^2 - 8*C*Hh*a^2*e*p6 + 8*C*Hh*a^2*e + 2*C*Hh*a*c*e*l + 6*C*Hh*a*e*p7*w + 4*C*Hh*c*e*p8 + C*a^2*e^2*l^2*t^2*w + 8*C*a^2*e^2*p6*w - 8*C*a^2*e^2*w - 2*C*a*c*e^2*l*w - 6*C*a*e^2*p7*w^2 - 4*C*c*e^2*p8*w - 12*Hh*a^3*e*p7*t^2 - 2*Hh*a^2*e*l^2*w - 4*a^4*e^2*p6*t^2 + a^3*c*e^2*l*t^2 + 6*a^3*e^2*l - 2*a^3*e^2*p5 + 12*a^3*e^2*p7*t^2*w - a^2*c*e^2*l^2 + 2*a^2*c*e^2*p8*t^2 + 2*a^2*e^2*l^2*w^2
noncomputable def restPW1j1 {R : Type} [Field R] (a c l w p6 p7 p8 t C e Hh E Z T Q D : R) :=
  10*C*E*Z*w + 4*C*Hh^2*Z*w + 18*C*Hh*T*w + 20*C*Hh*Z*a^2*e*t^4 - 4*C*Hh*Z*a*e*l*t^2 - 6*C*Hh*Z*c*e - 16*C*Hh*Z*e*w^2 - 4*C*Q*w - 8*C*T*a^2*e*t^4 + 8*C*T*c*e - 2*C*T*e*w^2 + 2*C*Z*a^2*e^2*t^4*w + 4*C*Z*a*e^2*l*t^2*w + 6*C*Z*e^2*w^3 + 12*D*Hh*a^2*w + 2*D*a^2*c*e*p6 - 4*D*a^2*c*e - 4*D*a^2*e*p6*w^2 - 4*D*a^2*e*w^2 + D*a*c^2*e*l + D*a*c*e*l*w^2 - 6*D*a*c*e*p7*w - 4*D*c^2*e*p8 + 2*D*c*e*p8*w^2 + 12*E*Z*a^2*t^2 - 88*Hh^2*Z*a^2*t^2 + 36*Hh*T*a^2*t^2 + 120*Hh*Z*a^2*e*t^2*w - 36*T*a^2*e*t^2*w - 12*Z*a^4*e^2*t^6 + 12*Z*a^2*c*e^2*t^2 - Z*a^2*e^2*l^2*t^2 - 8*Z*a^2*e^2*p6 - 20*Z*a^2*e^2*t^2*w^2 + 8*Z*a^2*e^2 + 2*Z*a*c*e^2*l + 6*Z*a*e^2*p7*w + 4*Z*c*e^2*p8
noncomputable def restPW1j2 {R : Type} [Field R] (a c l w t C e Hh Z T Q N : R) :=
  25*C*Hh*Z*e*t^2 - 12*C*T*e*t^2 - 11*C*Z*e^2*t^2*w - 8*Hh*T + 2*Hh*Z*e*w + 3*N*Z*e*t^2 + 4*Q + 10*T*e*w - 8*Z*a^2*e^2*t^4 - 2*Z*a*e^2*l*t^2 + Z*c*e^2 - 2*Z*e^2*w^2
noncomputable def restPW1j3 {R : Type} [Field R] (T : R) :=
  4*T

theorem shiftPW1j {R : Type} [Field R] (a c l w p5 p6 p7 p8 k t x d f L M J C e μ : R)
    (rel : C^2 = -4*a^2) :
    let v := L+C*(x-w)+a^2*t^2
    let p := M+C*(d-w1J c w t v)-2*a^2*x*t^2
    let q := J+C*(f-w2J c w t x v p)+a^2*(4*x^2-2*d)*t^2
    let Hh := e*x
    let E := e^2*d
    let F := e^3*f
    let Z := μ*L
    let T := μ*(e*M)
    let Q := μ*(e^2*J)
    let D := μ*(e*k^2)
    let N := e*L
    let I := e*(e*M)
    μ*e^3*directPW1i a c l w p5 p6 p7 p8 k t x d f v p q =
      4*C*((F-2*E*Hh)*Z+2*(E-Hh^2)*T+Hh*Q)+4*E*a^2*(μ*(e*k^2))+
      ((e*μ)*restPW1j0 a c l w p5 p6 p7 p8 t C e Hh +
       e*restPW1j1 a c l w p6 p7 p8 t C e Hh E Z T Q D +
       N*restPW1j2 a c l w t C e Hh Z T Q N +
       I*restPW1j3 T) := by
  intro v p q Hh E F Z T Q D N I
  unfold directPW1i restPW1j0 restPW1j1 restPW1j2 restPW1j3 Q T Z I N D F E Hh q p v w2J w1J
  linear_combination (μ*e^3*(C^2*(8*t^4*w^2 - 16*t^4*w*x + 8*t^4*x^2) + C*(-16*L*t^4*w + 16*L*t^4*x - 12*a^2*t^6*w + 12*a^2*t^6*x + 12*c*t^2*w - 12*c*t^2*x + 12*d*t^2*w - 12*d*t^2*x + 7*t^2*w^3 + 17*t^2*w^2*x - 43*t^2*w*x^2 + 19*t^2*x^3) + 8*L^2*t^4 + 12*L*a^2*t^6 - 12*L*c*t^2 - 12*L*d*t^2 + L*t^2*w^2 - 54*L*t^2*w*x + 41*L*t^2*x^2 + 12*M*t^2*w - 12*M*t^2*x + 4*a^4*t^8 - 8*a^2*c*t^4 - 8*a^2*d*t^4 - 2*a^2*t^4*w^2 - 34*a^2*t^4*w*x + 28*a^2*t^4*x^2 - 2*a*l*t^2*w^2 + 4*a*l*t^2*w*x - 2*a*l*t^2*x^2 + 4*c^2 + 8*c*d + 7*c*w^2 + 8*c*w*x - 7*c*x^2 + 4*d^2 - 2*d*w^2 + 18*d*w*x - 8*d*x^2 - 4*f*w + 4*f*x + 16*w^3*x - 14*w^2*x^2 + 2*w*x^3))*rel

end QSR.Integration.Ord.AxisField.Lower
