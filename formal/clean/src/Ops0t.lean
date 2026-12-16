import Signs0s
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0t
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 950000000
set_option maxRecDepth 220000
attribute [local instance] czW1f
noncomputable def full {L : Type} [Field L] (a c l p5 p6 p7 p8 u Y kp x d f Q1 Q2 Q3 : L) : L :=
  3*Q1^3*kp - 2*Q1^2*Y^2 + 2*Q1^2*Y*u*x + 15*Q1^2*a^2*kp^2 - 2*Q1^2*a*kp*l*u + Q1^2*c*u^2 + 10*Q1*Q2*Y*u - 8*Q1*Q2*u^2*x + 4*Q1*Q3*u^2 - 12*Q1*Y^2*a^2*kp - 80*Q1*Y*a^2*kp*u*x + 6*Q1*Y*a*p7*u^2 - 3*Q1*a^4*kp^3 + 4*Q1*a^3*kp^2*l*u - 38*Q1*a^2*c*kp*u^2 - 28*Q1*a^2*d*kp*u^2 - Q1*a^2*kp*l^2*u^2 + 44*Q1*a^2*kp*u^2*x^2 - 8*Q1*a^2*p6*u^3 + 8*Q1*a^2*u^3 + 2*Q1*a*c*l*u^3 + 4*Q1*c*p8*u^3 + 4*Q2^2*u^2 + 2*Q2*Y*a^2*kp*u + 12*Q2*a^2*kp*u^2*x - 4*Q3*a^2*kp*u^2 + 64*Y^3*a^2*u*x + 6*Y^2*a^4*kp^2 - 8*Y^2*a^3*kp*l*u + 28*Y^2*a^2*c*u^2 - 8*Y^2*a^2*d*u^2 + 2*Y^2*a^2*l^2*u^2 - 4*Y^2*a^2*p6*u^3 - 4*Y^2*a^2*u^3 - 56*Y^2*a^2*u^2*x^2 + Y^2*a*c*l*u^3 + 2*Y^2*c*p8*u^3 - 34*Y*a^4*kp^2*u*x + 16*Y*a^3*kp*l*u^2*x + 6*Y*a^3*kp*p7*u^2 + 32*Y*a^2*c*u^3*x + 72*Y*a^2*d*u^3*x - 16*Y*a^2*f*u^3 - 2*Y*a^2*l^2*u^3*x + 12*Y*a^2*u^4*x + 8*Y*a^2*u^3*x^3 - 6*Y*a*c*p7*u^4 + a^6*kp^4 - 2*a^5*kp^3*l*u + 5*a^4*c*kp^2*u^2 - 4*a^4*d*kp^2*u^2 + a^4*kp^2*l^2*u^2 + 60*a^4*kp^2*u^2*x^2 + 4*a^4*kp*p6*u^3 - 8*a^4*kp*u^3 - a^3*c*kp*l*u^3 - 8*a^3*kp*l*u^3*x^2 - 12*a^3*kp*p7*u^3*x + 6*a^3*l*u^4 - 2*a^3*p5*u^4 + 16*a^2*c^2*u^4 + 32*a^2*c*d*u^4 - 2*a^2*c*kp*p8*u^3 - a^2*c*l^2*u^4 + 2*a^2*c*p6*u^5 - 4*a^2*c*u^5 - 28*a^2*c*u^4*x^2 + 16*a^2*d^2*u^4 + 4*a^2*d*u^5 - 32*a^2*d*u^4*x^2 + 16*a^2*f*u^4*x + a*c^2*l*u^5 - 4*c^2*p8*u^5

noncomputable def vw {L : Type} [Field L] (D Y c u x : L) : L :=
  D*u + Y^2 - 2*Y*u*x + c*u^2

noncomputable def pw {L : Type} [Field L] (D E Y c d u x : L) : L :=
  2*D*Y - 2*D*u*x + E*u - 2*Y^2*x - 2*Y*d*u + 2*c*u^2*x

noncomputable def qw {L : Type} [Field L] (D E F Y c d f u x : L) : L :=
  2*D^2 - 8*D*Y*x - 4*D*d*u + 2*E*Y - 2*E*u*x + F*u - 2*Y^2*d + 4*Y^2*x^2 - 2*Y*f*u + 2*c*d*u^2 + 4*c*u^2*x^2

noncomputable def M1 {L : Type} [Field L] (Y a l r0 x : L) : L :=
  25*Y^2*r0 - 28*Y*x - 3*a^2*r0 - 2*a*l

noncomputable def M2 {L : Type} [Field L] (Y a c d l p7 r0 s0 x : L) : L :=
  51*Y^4*r0^2 - 184*Y^3*r0*x + 18*Y^3*s0 + 58*Y^2*a^2*r0^2 - 4*Y^2*a*l*r0 + 6*Y^2*c - 28*Y^2*d + 108*Y^2*x^2 - 88*Y*a^2*r0*x - 6*Y*a^2*s0 + 8*Y*a*l*x + 6*Y*a*p7 + 7*a^4*r0^2 + 4*a^3*l*r0 + 2*a^2*c - 4*a^2*d + a^2*l^2 + 60*a^2*x^2

noncomputable def M3 {L : Type} [Field L] (D E F Y a c d f l p5 p6 p7 p8 u x : L) : L :=
  11*D^3 - 132*D^2*Y*x - 2*D^2*a*l + 34*D*E*Y + 36*D*Y^2*c - 76*D*Y^2*d + 244*D*Y^2*x^2 + 8*D*Y*a*l*x + 6*D*Y*a*p7 - 8*D*a^2*c - 12*D*a^2*d - D*a^2*l^2 + 20*D*a^2*x^2 - 68*E*Y^2*x + 20*E*a^2*x + 4*F*Y^2 - 4*F*a^2 - 28*Y^3*c*x + 104*Y^3*d*x - 8*Y^3*f - 80*Y^3*x^3 - 12*Y^2*a^2*p6 + 4*Y^2*a^2 - Y^2*a*c*l - 8*Y^2*a*l*x^2 - 12*Y^2*a*p7*x + 6*Y^2*c*p8 - 28*Y*a^2*c*x + 104*Y*a^2*d*x - 8*Y*a^2*f - 80*Y*a^2*x^3 + 4*a^4*p6 - 8*a^4 + 3*a^3*c*l - 8*a^3*l*x^2 - 12*a^3*p7*x - 2*a^2*c*p8 + u^3*(4*c^3 + 8*c^2*d + 16*c^2*x^2) + u^2*(11*D*c^2 - 8*D*c*d - 16*D*c*x^2 + 4*F*c - 32*Y*c*d*x - 8*Y*c*f - 6*a^2*c*p6 + 4*a^2*c + 4*a^2*d + a*c^2*l) + u*(18*D^2*c - 16*D^2*d + 32*D^2*x^2 - 32*D*E*x + 4*D*F - 52*D*Y*c*x + 80*D*Y*d*x - 8*D*Y*f - 32*D*Y*x^3 - 8*D*a^2*p6 + 8*D*a^2 - 2*D*a*c*l + 4*D*c*p8 + 4*E^2 + 18*E*Y*c - 16*E*Y*d + 32*E*Y*x^2 - 8*F*Y*x + 9*Y^2*c^2 - 20*Y^2*c*d - 8*Y^2*c*x^2 + 16*Y^2*d^2 - 32*Y^2*d*x^2 + 16*Y^2*f*x + 16*Y*a^2*p6*x - 4*Y*a^2*x + 4*Y*a*c*l*x - 8*Y*c*p8*x + 6*a^3*l - 2*a^3*p5 - 7*a^2*c^2 - 4*a^2*c*d - 2*a^2*c*l^2 + 24*a^2*c*x^2 + 16*a^2*d^2 - 32*a^2*d*x^2 + 16*a^2*f*x)


end QSR.Integration.Ord.AxisField.Lower.Time0t
