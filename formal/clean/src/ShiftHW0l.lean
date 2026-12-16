import JointCases150
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

noncomputable def restH1W0l {L : Type} [Field L] (a c l p5 p6 p7 p8 p11 p14 p16 t C e B X E Z M J : L) : L :=
  48*B^3*C*a^2*l^2 + 576*B^3*a^3*p7 - 30*B^2*C*X*a^2*l^2 + 36*B^2*C*Z*a*p7 + 552*B^2*C*a^3*e*p7*t^2 - 360*B^2*X*a^3*p7 - 9752*B^2*Z*a^4*t^4 + 912*B^2*Z*a^3*l*t^2 + 1704*B^2*Z*a^2*c - 30*B^2*Z*a^2*l^2 - 184*B^2*a^4*e*l^2*t^2 - 544*B^2*a^4*e*p6 + 296*B^2*a^4*e + 136*B^2*a^3*c*e*l + 272*B^2*a^2*c*e*p8 + 18*B*C*E*a^2*l^2 - 36*B*C*M*a*p7 - 444*B*C*X*a^3*e*p7*t^2 - 2366*B*C*Z^2*a^2*t^4 + 276*B*C*Z^2*a*l*t^2 + 96*B*C*Z^2*c - 3076*B*C*Z*a^4*e*t^6 + 352*B*C*Z*a^3*e*l*t^4 + 1656*B*C*Z*a^2*c*e*t^2 - 78*B*C*Z*a^2*e*l^2*t^2 + 24*B*C*Z*a^2*e*p6 + 24*B*C*Z*a^2*e - 138*B*C*Z*a*c*e*l - 12*B*C*Z*c*e*p8 - 62*B*C*a^4*e^2*l^2*t^4 - 232*B*C*a^4*e^2*p6*t^2 + 112*B*C*a^4*e^2*t^2 + 58*B*C*a^3*c*e^2*l*t^2 + 120*B*C*a^3*e^2*l - 24*B*C*a^3*e^2*p5 + 36*B*C*a^2*c*e^2*l^2 + 116*B*C*a^2*c*e^2*p8*t^2 + 216*B*E*a^3*p7 + 1008*B*M*a^4*t^4 + 48*B*M*a^3*l*t^2 + 48*B*M*a^2*c + 18*B*M*a^2*l^2 + 5424*B*X*Z*a^4*t^4 - 1344*B*X*Z*a^3*l*t^2 - 768*B*X*Z*a^2*c + 148*B*X*a^4*e*l^2*t^2 + 288*B*X*a^4*e*p6 - 24*B*X*a^4*e - 72*B*X*a^3*c*e*l - 144*B*X*a^2*c*e*p8 - 588*B*Z*a^3*e*p7*t^2 - 744*B*a^5*e^2*p7*t^4 + 408*B*a^3*c*e^2*p7 + 36*C*E*Z*a*p7 + 108*C*E*a^3*e*p7*t^2 + 36*C*M*X*a*p7 + 540*C*M*Z*a^2*t^4 + 328*C*M*a^4*e*t^6 - 328*C*M*a^2*c*e*t^2 + 292*C*X*Z^2*a^2*t^4 - 180*C*X*Z^2*a*l*t^2 - 18*C*X*Z^2*c + 656*C*X*Z*a^4*e*t^6 - 256*C*X*Z*a^3*e*l*t^4 - 84*C*X*Z*a^2*c*e*t^2 + 60*C*X*Z*a^2*e*l^2*t^2 - 24*C*X*Z*a^2*e*p6 - 24*C*X*Z*a^2*e + 42*C*X*Z*a*c*e*l + 12*C*X*Z*c*e*p8 + 44*C*X*a^4*e^2*l^2*t^4 + 232*C*X*a^4*e^2*p6*t^2 - 112*C*X*a^4*e^2*t^2 - 58*C*X*a^3*c*e^2*l*t^2 - 120*C*X*a^3*e^2*l + 24*C*X*a^3*e^2*p5 - 18*C*X*a^2*c*e^2*l^2 - 116*C*X*a^2*c*e^2*p8*t^2 - 36*C*Z^2*a*e*p7*t^2 - 144*C*Z*a^3*e^2*p7*t^4 + 36*C*Z*a*c*e^2*p7 - 108*C*a^5*e^3*p7*t^6 + 108*C*a^3*c*e^3*p7*t^2 - 1152*E*Z*a^4*t^4 + 48*E*Z*a^3*l*t^2 + 240*E*Z*a^2*c - 36*E*a^4*e*l^2*t^2 - 288*E*a^4*e*p6 + 160*E*a^4*e + 72*E*a^3*c*e*l + 144*E*a^2*c*e*p8 + 48*J*a^4*t^4 - 48*J*a^2*c - 720*M*X*a^4*t^4 - 48*M*X*a^3*l*t^2 - 144*M*X*a^2*c + 36*M*Z*a*p7 + 108*M*a^3*e*p7*t^2 + 608*X^2*Z*a^4*t^4 + 480*X^2*Z*a^3*l*t^2 + 48*X^2*Z*a^2*c - 48*X^2*a^4*e + 144*X*Z*a^3*e*p7*t^2 + 528*X*a^5*e^2*p7*t^4 - 144*X*a^3*c*e^2*p7 + 540*Z^3*a^2*t^4 - 60*Z^3*a*l*t^2 - 6*Z^3*c + 1876*Z^2*a^4*e*t^6 - 152*Z^2*a^3*e*l*t^4 - 614*Z^2*a^2*c*e*t^2 + 30*Z^2*a^2*e*l^2*t^2 - 12*Z^2*a^2*e*p6 - 12*Z^2*a^2*e + 21*Z^2*a*c*e*l + 6*Z^2*c*e*p8 + 1344*Z*a^6*e^2*t^8 - 48*Z*a^5*e^2*l*t^6 - 1584*Z*a^4*c*e^2*t^4 + 44*Z*a^4*e^2*l^2*t^4 + 232*Z*a^4*e^2*p6*t^2 - 112*Z*a^4*e^2*t^2 - 10*Z*a^3*c*e^2*l*t^2 - 120*Z*a^3*e^2*l + 24*Z*a^3*e^2*p5 + 240*Z*a^2*c^2*e^2 - 18*Z*a^2*c*e^2*l^2 - 116*Z*a^2*c*e^2*p8*t^2 + 36*a^6*e^3*l^2*t^6 + 296*a^6*e^3*p6*t^4 - 240*a^6*e^3*t^4 - 74*a^5*c*e^3*l*t^4 - 78*a^5*e^3*l*t^2 + 10*a^5*e^3*p5*t^2 - 37*a^4*c*e^3*l^2*t^2 - 304*a^4*c*e^3*p6 - 148*a^4*c*e^3*p8*t^4 + 272*a^4*c*e^3 + 12*a^4*e^3*l^2*p6 - 6*a^4*e^3*l^2 + 6*a^4*e^3*l*p5 + 192*a^4*e^3*p11*t^2 - 48*a^4*e^3*p14*t^2 - 12*a^4*e^3*p16 + 48*a^4*e^3*p6*p8*t^2 + 6*a^4*e^3*p7^2*t^2 + 96*a^4*e^3*p8*t^2 + 64*a^3*c^2*e^3*l + 3*a^3*c*e^3*l^3 + 176*a^2*c^2*e^3*p8 - 6*a^2*c*e^3*l^2*p8 - 36*a^2*c*e^3*p8^2*t^2

noncomputable def restH2W0l {L : Type} [Field L] (a c l p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 t C e B X E F Z M J j0 j1 j2 D : L) : L :=
  3300*B^3*C*a^2*j0*t^2 - 216*B^3*C*a*j0*l + 36*B^2*C*D*a*c*p7 - 2104*B^2*C*X*a^2*j0*t^2 + 120*B^2*C*X*a*j0*l - 452*B^2*C*a^2*j1*t^2 + 96*B^2*C*a*j1*l - 24*B^2*D*a^4*p6*t^2 - 48*B^2*D*a^4*t^2 + 6*B^2*D*a^3*c*l*t^2 + 30*B^2*D*a^3*l + 6*B^2*D*a^3*p5 - 3*B^2*D*a^2*c*l^2 + 12*B^2*D*a^2*c*p8*t^2 + 192*B^2*D*a^2*p11 - 48*B^2*D*a^2*p14 + 48*B^2*D*a^2*p6*p8 + 6*B^2*D*a^2*p7^2 + 96*B^2*D*a^2*p8 - 36*B^2*D*c*p8^2 - 2816*B^2*Z*a^2*j0*t^2 + 60*B^2*Z*a*j0*l - 36*B*C*D*X*a*c*p7 - 12*B*C*D*Z*a^2*t^2 - 60*B*C*D*a^4*e*t^4 - 12*B*C*D*a^2*c*e*p6 + 12*B*C*D*a^2*c*e - 6*B*C*D*a*c^2*e*l + 24*B*C*D*c^2*e*p8 + 604*B*C*E*a^2*j0*t^2 - 96*B*C*E*a*j0*l + 1240*B*C*X^2*a^2*j0*t^2 - 684*B*C*X*a^2*j1*t^2 - 96*B*C*X*a*j1*l - 198*B*C*Z^2*j0*t^2 + 116*B*C*a^2*j2*t^2 - 192*B*D*X*a^4*t^2 - 96*B*D*X*a^3*l - 36*B*D*Z*a*c*p7 - 36*B*D*a^3*c*e*p7*t^2 - 216*B*D*a^3*e*p10 + 72*B*D*a^3*e*p13 - 36*B*D*a^3*e*p6*p7 - 144*B*D*a^3*e*p7 + 18*B*D*a^2*c*e*l*p7 - 72*B*D*a*c*e*p15 + 72*B*D*a*c*e*p7*p8 + 436*B*M*a^2*j0*t^2 - 96*B*M*a*j0*l + 1484*B*X*Z*a^2*j0*t^2 + 12*C*D*M*a^2*t^2 - 48*C*D*X*Z*a^2*t^2 - 24*C*D*X*a^4*e*t^4 + 12*C*D*X*a^2*c*e*p6 + 24*C*D*X*a^2*c*e + 6*C*D*X*a*c^2*e*l - 24*C*D*X*c^2*e*p8 + 544*C*E*X*a^2*j0*t^2 - 328*C*E*a^2*j1*t^2 - 212*C*F*a^2*j0*t^2 - 864*C*X^3*a^2*j0*t^2 + 808*C*X^2*a^2*j1*t^2 + 120*C*X*Z^2*j0*t^2 - 116*C*X*a^2*j2*t^2 + 24*D*E*a^4*t^2 + 192*D*X^2*a^4*t^2 + 36*D*X*a^3*e*p7 + 48*D*Z*a^4*e*t^4 + 12*D*Z*a^2*c*e*p6 + 6*D*Z*a*c^2*e*l - 24*D*Z*c^2*e*p8 + 48*D*a^6*e^2*t^6 + 12*D*a^4*c*e^2*p6*t^2 - 48*D*a^4*c*e^2*t^2 - 72*D*a^4*e^2*p12 + 144*D*a^4*e^2*p6 + 192*D*a^4*e^2*p9 - 72*D*a^4*e^2 + 6*D*a^3*c^2*e^2*l*t^2 - 18*D*a^3*c*e^2*l*p6 - 6*D*a^3*c*e^2*l - 18*D*a^3*c*e^2*p5 - 3*D*a^2*c^2*e^2*l^2 - 24*D*a^2*c^2*e^2*p8*t^2 - 48*D*a^2*c*e^2*p11 + 24*D*a^2*c*e^2*p14 + 12*D*a^2*c*e^2*p6*p8 - 30*D*a^2*c*e^2*p7^2 - 48*D*a^2*c*e^2*p8 + 18*D*a*c^2*e^2*l*p8 - 132*E*Z*a^2*j0*t^2 - 164*J*a^2*j0*t^2 + 904*M*X*a^2*j0*t^2 - 188*M*a^2*j1*t^2 - 912*X^2*Z*a^2*j0*t^2 + 30*Z^3*j0*t^2

noncomputable def restH3W0l {L : Type} [Field L] (a c l p6 p8 C B X E Z M j0 D : L) : L :=
  168*B^3*C*j0 - 90*B^2*C*X*j0 - 24*B^2*D*a^2*p6 + 48*B^2*D*a^2 + 6*B^2*D*a*c*l + 12*B^2*D*c*p8 - 30*B^2*Z*j0 + 78*B*C*E*j0 - 72*B*D*X*a^2 + 78*B*M*j0 + 48*D*E*a^2 + 96*D*X^2*a^2

noncomputable def restH4W0l {L : Type} [Field L] (a C B X j0 D : L) : L :=
  -156*B^2*C*j0 + 156*B*C*X*j0 - 12*B*D*a^2 + 24*D*X*a^2

noncomputable def restH5W0l {L : Type} [Field L] (a D : L) : L :=
  -12*D*a^2

theorem shiftHW0l {F₀ : Type} [Field F₀] (a c l w p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 k t x d f g L m1 m2 m3 C e μ : F₀) (hc : C^2= -4*a^2) :
    let v := L+C*(x-w)+a^2*t^2
    let p := m1+C*(d-w1J c w t v)-2*a^2*x*t^2
    let q := m2+C*(f-w2J c w t x v p)+a^2*(4*x^2-2*d)*t^2
    let r := m3+C*(g-w3J c w t x d v p q)+a^2*(-8*x^3+12*x*d-2*f)*t^2
    let B := e*w
    let X := e*x
    let E := e^2*d
    let F := e^3*f
    let G := e^4*g
    let Z := e*L
    let M := e*(e*m1)
    let J := e*(e^2*m2)
    let j0 := μ*L
    let j1 := μ*(e*m1)
    let j2 := μ*(e^2*m2)
    let j3 := μ*(e^3*m3)
    let D := μ*(e*k^2)
    μ*e^4*directHW1j a c l w p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 k t x d f g v p q r=
    (1656*B^4*a^2*j0 + 24*B^3*C*D*a^2*p6 - 36*B^3*C*D*a^2 - 6*B^3*C*D*a*c*l - 12*B^3*C*D*c*p8 - 1152*B^3*X*a^2*j0 - 24*B^3*a^2*j1 - 24*B^2*C*D*X*a^2*p6 + 144*B^2*C*D*X*a^2 + 6*B^2*C*D*X*a*c*l + 12*B^2*C*D*X*c*p8 + 792*B^2*E*a^2*j0 + 240*B^2*X^2*a^2*j0 + 72*B^2*X*a^2*j1 - 264*B^2*a^2*j2 - 60*B*C*D*E*a^2 - 168*B*C*D*X^2*a^2 - 480*B*E*X*a^2*j0 + 96*B*E*a^2*j1 - 216*B*F*a^2*j0 - 144*B*X^2*a^2*j1 + 312*B*X*a^2*j2 + 48*B*a^2*j3 + 72*C*D*E*X*a^2 - 12*C*D*F*a^2 + 96*C*D*X^3*a^2 + 96*E^2*a^2*j0 - 96*E*X*a^2*j1 - 48*E*a^2*j2 + 96*F*X*a^2*j0 + 48*F*a^2*j1 + 48*G*a^2*j0 - 96*X^2*a^2*j2 - 48*X*a^2*j3 +
    (e*μ)*restH1W0l a c l p5 p6 p7 p8 p11 p14 p16 t C e B X E Z M J +
    e*restH2W0l a c l p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 t C e B X E F Z M J j0 j1 j2 D +
    Z*restH3W0l a c l p6 p8 C B X E Z M j0 D +
    M*restH4W0l a C B X j0 D +
    J*restH5W0l a D) := by
  intro v p q r B X E F G Z M J j0 j1 j2 j3 D
  unfold directHW1j restH1W0l restH2W0l restH3W0l restH4W0l restH5W0l D j3 j2 j1 j0 J M Z G F E X B r q p v w3J w2J w1J
  linear_combination (μ*e^4*(-304*C^2*a^2*t^6*w^2 + 608*C^2*a^2*t^6*w*x - 304*C^2*a^2*t^6*x^2 + 108*C^2*t^2*w^4 - 354*C^2*t^2*w^3*x + 414*C^2*t^2*w^2*x^2 - 198*C^2*t^2*w*x^3 + 30*C^2*t^2*x^4 + 656*C*L*a^2*t^6*w - 656*C*L*a^2*t^6*x - 354*C*L*t^2*w^3 + 828*C*L*t^2*w^2*x - 594*C*L*t^2*w*x^2 + 120*C*L*t^2*x^3 + 444*C*a^4*t^8*w - 444*C*a^4*t^8*x - 444*C*a^2*c*t^4*w + 444*C*a^2*c*t^4*x - 444*C*a^2*d*t^4*w + 444*C*a^2*d*t^4*x + 12*C*a^2*k^2*t^4*w - 12*C*a^2*k^2*t^4*x - 1322*C*a^2*t^4*w^3 + 1604*C*a^2*t^4*w^2*x + 314*C*a^2*t^4*w*x^2 - 596*C*a^2*t^4*x^3 + 156*C*a*l*t^2*w^3 - 372*C*a*l*t^2*w^2*x + 276*C*a*l*t^2*w*x^2 - 60*C*a*l*t^2*x^3 - 36*C*a*p7*t^2*w^2 + 72*C*a*p7*t^2*w*x - 36*C*a*p7*t^2*x^2 + 84*C*c*w^3 - 174*C*c*w^2*x + 96*C*c*w*x^2 - 6*C*c*x^3 + 78*C*d*w^3 - 156*C*d*w^2*x + 78*C*d*w*x^2 + 108*C*w^5 - 246*C*w^4*x + 168*C*w^3*x^2 - 30*C*w^2*x^3 - 352*L^2*a^2*t^6 + 414*L^2*t^2*w^2 - 594*L^2*t^2*w*x + 180*L^2*t^2*x^2 - 492*L*a^4*t^8 + 492*L*a^2*c*t^4 + 492*L*a^2*d*t^4 - 12*L*a^2*k^2*t^4 + 3196*L*a^2*t^4*w^2 - 1860*L*a^2*t^4*w*x - 844*L*a^2*t^4*x^2 - 372*L*a*l*t^2*w^2 + 552*L*a*l*t^2*w*x - 180*L*a*l*t^2*x^2 + 72*L*a*p7*t^2*w - 72*L*a*p7*t^2*x - 174*L*c*w^2 + 192*L*c*w*x - 18*L*c*x^2 - 156*L*d*w^2 + 156*L*d*w*x - 246*L*w^4 + 336*L*w^3*x - 90*L*w^2*x^2 - 140*a^6*t^10 + 280*a^4*c*t^6 + 280*a^4*d*t^6 - 12*a^4*k^2*t^6 + 1072*a^4*t^6*w^2 + 140*a^4*t^6*w*x - 932*a^4*t^6*x^2 - 200*a^3*l*t^4*w^2 + 304*a^3*l*t^4*w*x - 104*a^3*l*t^4*x^2 + 144*a^3*p7*t^4*w - 144*a^3*p7*t^4*x - 140*a^2*c^2*t^2 - 280*a^2*c*d*t^2 + 12*a^2*c*k^2*t^2 - 914*a^2*c*t^2*w^2 + 200*a^2*c*t^2*w*x + 434*a^2*c*t^2*x^2 - 140*a^2*d^2*t^2 + 12*a^2*d*k^2*t^2 - 440*a^2*d*t^2*w^2 - 420*a^2*d*t^2*w*x + 580*a^2*d*t^2*x^2 + 164*a^2*f*t^2*w - 164*a^2*f*t^2*x + 24*a^2*k^2*t^2*w^2 + 36*a^2*k^2*t^2*w*x - 48*a^2*k^2*t^2*x^2 + 48*a^2*l^2*t^2*w^2 - 78*a^2*l^2*t^2*w*x + 30*a^2*l^2*t^2*x^2 - 492*a^2*m1*t^4*w + 492*a^2*m1*t^4*x - 12*a^2*p6*w^2 + 24*a^2*p6*w*x - 12*a^2*p6*x^2 - 888*a^2*t^2*w^4 + 352*a^2*t^2*w^3*x + 160*a^2*t^2*w^2*x^2 + 548*a^2*t^2*w*x^3 - 312*a^2*t^2*x^4 - 12*a^2*w^2 + 24*a^2*w*x - 12*a^2*x^2 + 117*a*c*l*w^2 - 138*a*c*l*w*x + 21*a*c*l*x^2 - 36*a*c*p7*w + 36*a*c*p7*x + 96*a*d*l*w^2 - 96*a*d*l*w*x - 36*a*d*p7*w + 36*a*d*p7*x + 156*a*l*w^4 - 216*a*l*w^3*x + 60*a*l*w^2*x^2 - 36*a*p7*w^3 + 36*a*p7*w^2*x + 6*c*p8*w^2 - 12*c*p8*w*x + 6*c*p8*x^2 + 78*m1*w^3 - 156*m1*w^2*x + 78*m1*w*x^2))*hc

end QSR.Integration.Ord.AxisField.Lower
