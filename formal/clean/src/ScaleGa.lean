import Final0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TraceGa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r Time0t
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 800000000
set_option maxRecDepth 130000
attribute [local instance] czW1f

noncomputable def weighted {L : Type} [Field L] (a c l p5 p6 p7 p8 B u Y x d f D E F : L) : L :=
  B^6*a^6 - 2*B^6*a^5*l*u + 2*B^6*a^4*c*u^2 + B^6*a^4*l^2*u^2 + 4*B^6*a^4*p6*u^3 - 8*B^6*a^4*u^3 + 3*B^6*a^3*c*l*u^3 + 6*B^6*a^3*l*u^4 - 2*B^6*a^3*p5*u^4 - 7*B^6*a^2*c^2*u^4 - 2*B^6*a^2*c*l^2*u^4 - 6*B^6*a^2*c*p6*u^5 - 2*B^6*a^2*c*p8*u^3 + 4*B^6*a^2*c*u^5 + B^6*a*c^2*l*u^5 + 4*B^6*c^3*u^6 + 6*B^5*Y*a^3*p7*u^2 - 12*B^5*a^3*p7*u^2*x - 3*B^4*D*a^4 + 4*B^4*D*a^3*l*u - 8*B^4*D*a^2*c*u^2 - B^4*D*a^2*l^2*u^2 - 8*B^4*D*a^2*p6*u^3 + 8*B^4*D*a^2*u^3 - 2*B^4*D*a*c*l*u^3 + 11*B^4*D*c^2*u^4 + 4*B^4*D*c*p8*u^3 + 3*B^4*Y^2*a^4 - 4*B^4*Y^2*a^3*l*u + 8*B^4*Y^2*a^2*c*u^2 + B^4*Y^2*a^2*l^2*u^2 - 12*B^4*Y^2*a^2*p6*u^3 + 4*B^4*Y^2*a^2*u^3 - B^4*Y^2*a*c*l*u^3 + 9*B^4*Y^2*c^2*u^4 + 6*B^4*Y^2*c*p8*u^3 - 28*B^4*Y*a^4*x + 8*B^4*Y*a^3*l*u*x - 28*B^4*Y*a^2*c*u^2*x + 16*B^4*Y*a^2*p6*u^3*x - 4*B^4*Y*a^2*u^3*x + 4*B^4*Y*a*c*l*u^3*x - 8*B^4*Y*c*p8*u^3*x - 4*B^4*a^4*d + 60*B^4*a^4*x^2 - 8*B^4*a^3*l*u*x^2 - 4*B^4*a^2*c*d*u^2 + 24*B^4*a^2*c*u^2*x^2 + 4*B^4*a^2*d*u^3 + 8*B^4*c^2*d*u^4 + 16*B^4*c^2*u^4*x^2 + 6*B^3*D*Y*a*p7*u^2 + 6*B^3*Y^3*a*p7*u^2 - 12*B^3*Y^2*a*p7*u^2*x + 7*B^2*D^2*a^2 - 2*B^2*D^2*a*l*u + 18*B^2*D^2*c*u^2 + 22*B^2*D*Y^2*a^2 - 4*B^2*D*Y^2*a*l*u + 36*B^2*D*Y^2*c*u^2 - 88*B^2*D*Y*a^2*x + 8*B^2*D*Y*a*l*u*x - 52*B^2*D*Y*c*u^2*x - 12*B^2*D*a^2*d + 20*B^2*D*a^2*x^2 - 8*B^2*D*c*d*u^2 - 16*B^2*D*c*u^2*x^2 - 6*B^2*E*Y*a^2 + 18*B^2*E*Y*c*u^2 + 20*B^2*E*a^2*x - 4*B^2*F*a^2 + 4*B^2*F*c*u^2 + 3*B^2*Y^4*a^2 - 2*B^2*Y^4*a*l*u + 6*B^2*Y^4*c*u^2 - 56*B^2*Y^3*a^2*x + 8*B^2*Y^3*a*l*u*x - 28*B^2*Y^3*c*u^2*x - 32*B^2*Y^2*a^2*d + 168*B^2*Y^2*a^2*x^2 - 8*B^2*Y^2*a*l*u*x^2 - 20*B^2*Y^2*c*d*u^2 - 8*B^2*Y^2*c*u^2*x^2 + 104*B^2*Y*a^2*d*x - 8*B^2*Y*a^2*f - 80*B^2*Y*a^2*x^3 - 32*B^2*Y*c*d*u^2*x - 8*B^2*Y*c*f*u^2 + 16*B^2*a^2*d^2 - 32*B^2*a^2*d*x^2 + 16*B^2*a^2*f*x + 11*D^3 + 51*D^2*Y^2 - 132*D^2*Y*x - 16*D^2*d + 32*D^2*x^2 + 34*D*E*Y - 32*D*E*x + 4*D*F + 25*D*Y^4 - 184*D*Y^3*x - 76*D*Y^2*d + 244*D*Y^2*x^2 + 80*D*Y*d*x - 8*D*Y*f - 32*D*Y*x^3 + 4*E^2 + 18*E*Y^3 - 68*E*Y^2*x - 16*E*Y*d + 32*E*Y*x^2 + 4*F*Y^2 - 8*F*Y*x + Y^6 - 28*Y^5*x - 28*Y^4*d + 108*Y^4*x^2 + 104*Y^3*d*x - 8*Y^3*f - 80*Y^3*x^3 + 16*Y^2*d^2 - 32*Y^2*d*x^2 + 16*Y^2*f*x

theorem scaleRow {L : Type} [Field L] (a c l p5 p6 p7 p8 B u Y x d f D E F : L) :
    B^6*full a c l p5 p6 p7 p8 u Y 1 x d f
      (vw D Y c u x) (pw D E Y c d u x) (qw D E F Y c d f u x)=
    weighted a c l p5 p6 p7 p8 B u (B*Y) ((B*u)*x) ((B*u)^2*d)
      ((B*u)^3*f) (B*(B*u)*D) (B*(B*u)^2*E) (B*(B*u)^3*F) := by
  unfold full vw pw qw weighted
  ring

theorem valueRow {L : Type} [Field L] (a c l p5 p6 p7 p8 u : L) :
    weighted a c l p5 p6 p7 p8 0 u 1 0 0 0 0 0 0 = 1 := by
  unfold weighted
  simp

end QSR.Integration.Ord.AxisField.Lower.TraceGa
