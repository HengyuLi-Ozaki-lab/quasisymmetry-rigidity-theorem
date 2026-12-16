import JointCases150
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

noncomputable def restP1W0l {L : Type} [Field L] (a c l p5 p6 p7 p8 t C e B X Z M : L) : L :=
  -6*B^2*C*a*p7 + 2*B^2*a^2*l^2 + 6*B*C*X*a*p7 + 2*B*C*Z*a^2*t^4 + 4*B*C*Z*a*l*t^2 + B*C*a^2*e*l^2*t^2 + 8*B*C*a^2*e*p6 - 8*B*C*a^2*e - 2*B*C*a*c*e*l - 4*B*C*c*e*p8 - 2*B*X*a^2*l^2 + 6*B*Z*a*p7 + 12*B*a^3*e*p7*t^2 - 8*C*M*a^2*t^4 + 8*C*M*c + 20*C*X*Z*a^2*t^4 - 4*C*X*Z*a*l*t^2 - 6*C*X*Z*c - C*X*a^2*e*l^2*t^2 - 8*C*X*a^2*e*p6 + 8*C*X*a^2*e + 2*C*X*a*c*e*l + 4*C*X*c*e*p8 - 12*X*a^3*e*p7*t^2 - 8*Z^2*a^2*t^4 - 2*Z^2*a*l*t^2 + Z^2*c - 12*Z*a^4*e*t^6 + 12*Z*a^2*c*e*t^2 - Z*a^2*e*l^2*t^2 - 8*Z*a^2*e*p6 + 8*Z*a^2*e + 2*Z*a*c*e*l + 4*Z*c*e*p8 - 4*a^4*e^2*p6*t^2 + a^3*c*e^2*l*t^2 + 6*a^3*e^2*l - 2*a^3*e^2*p5 - a^2*c*e^2*l^2 + 2*a^2*c*e^2*p8*t^2

noncomputable def restP2W0l {L : Type} [Field L] (a c l p6 p7 p8 t C e B X E Z M j0 j1 D : L) : L :=
  -20*B^2*a^2*j0*t^2 - 11*B*C*Z*j0*t^2 - 6*B*D*a*c*p7 + 120*B*X*a^2*j0*t^2 - 36*B*a^2*j1*t^2 - 12*C*M*j0*t^2 + 25*C*X*Z*j0*t^2 + 2*D*a^2*c*e*p6 - 4*D*a^2*c*e + D*a*c^2*e*l - 4*D*c^2*e*p8 + 12*E*a^2*j0*t^2 - 88*X^2*a^2*j0*t^2 + 36*X*a^2*j1*t^2 + 3*Z^2*j0*t^2

noncomputable def restP3W0l {L : Type} [Field L] (B X j0 : L) : L :=
  -2*B^2*j0 + 2*B*X*j0

noncomputable def restP4W0l {L : Type} [Field L] (B X j0 j1 : L) : L :=
  10*B*j0 - 8*X*j0 + 4*j1

noncomputable def restP5W0l {L : Type} [Field L] (j0 : L) : L :=
  4*j0

theorem shiftPW0l {F₀ : Type} [Field F₀] (a c l w p5 p6 p7 p8 k t x d f L m1 m2 C e μ : F₀) (hc : C^2= -4*a^2) :
    let v := L+C*(x-w)+a^2*t^2
    let p := m1+C*(d-w1J c w t v)-2*a^2*x*t^2
    let q := m2+C*(f-w2J c w t x v p)+a^2*(4*x^2-2*d)*t^2
    let B := e*w
    let X := e*x
    let E := e^2*d
    let F := e^3*f
    let Z := e*L
    let M := e*(e*m1)
    let J := e*(e^2*m2)
    let j0 := μ*L
    let j1 := μ*(e*m1)
    let j2 := μ*(e^2*m2)
    let D := μ*(e*k^2)
    μ*e^3*directPW1i a c l w p5 p6 p7 p8 k t x d f v p q=
    (6*B^3*C*j0 - 16*B^2*C*X*j0 - 2*B^2*C*j1 - 4*B^2*D*a^2*p6 - 4*B^2*D*a^2 + B^2*D*a*c*l + 2*B^2*D*c*p8 + 10*B*C*E*j0 + 4*B*C*X^2*j0 + 18*B*C*X*j1 - 4*B*C*j2 + 12*B*D*X*a^2 - 8*C*E*X*j0 + 8*C*E*j1 + 4*C*F*j0 - 8*C*X^2*j1 + 4*C*X*j2 + 4*D*E*a^2 +
    (e*μ)*restP1W0l a c l p5 p6 p7 p8 t C e B X Z M +
    e*restP2W0l a c l p6 p7 p8 t C e B X E Z M j0 j1 D +
    Z*restP3W0l B X j0 +
    M*restP4W0l B X j0 j1 +
    J*restP5W0l j0) := by
  intro v p q B X E F Z M J j0 j1 j2 D
  unfold directPW1i restP1W0l restP2W0l restP3W0l restP4W0l restP5W0l D j2 j1 j0 J M Z F E X B q p v w2J w1J
  linear_combination (μ*e^3*(8*C^2*t^4*w^2 - 16*C^2*t^4*w*x + 8*C^2*t^4*x^2 - 16*C*L*t^4*w + 16*C*L*t^4*x - 12*C*a^2*t^6*w + 12*C*a^2*t^6*x + 12*C*c*t^2*w - 12*C*c*t^2*x + 12*C*d*t^2*w - 12*C*d*t^2*x + 7*C*t^2*w^3 + 17*C*t^2*w^2*x - 43*C*t^2*w*x^2 + 19*C*t^2*x^3 + 8*L^2*t^4 + 12*L*a^2*t^6 - 12*L*c*t^2 - 12*L*d*t^2 + L*t^2*w^2 - 54*L*t^2*w*x + 41*L*t^2*x^2 + 4*a^4*t^8 - 8*a^2*c*t^4 - 8*a^2*d*t^4 - 2*a^2*t^4*w^2 - 34*a^2*t^4*w*x + 28*a^2*t^4*x^2 - 2*a*l*t^2*w^2 + 4*a*l*t^2*w*x - 2*a*l*t^2*x^2 + 4*c^2 + 8*c*d + 7*c*w^2 + 8*c*w*x - 7*c*x^2 + 4*d^2 - 2*d*w^2 + 18*d*w*x - 8*d*x^2 - 4*f*w + 4*f*x + 12*m1*t^2*w - 12*m1*t^2*x + 16*w^3*x - 14*w^2*x^2 + 2*w*x^3))*hc

end QSR.Integration.Ord.AxisField.Lower
