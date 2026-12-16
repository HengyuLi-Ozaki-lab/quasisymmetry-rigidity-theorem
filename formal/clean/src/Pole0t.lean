import Ops0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0t
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 950000000
set_option maxRecDepth 220000
attribute [local instance] czW1f
noncomputable def rest {L : Type} [Field L] (B D E F Y a c d f l p5 p6 p7 p8 u x : L) : L :=
  B^5*a^6 - 2*B^5*a^5*l*u + 2*B^5*a^4*c*u^2 - 4*B^5*a^4*d*u^2 + B^5*a^4*l^2*u^2 + 4*B^5*a^4*p6*u^3 - 8*B^5*a^4*u^3 + 60*B^5*a^4*u^2*x^2 + 3*B^5*a^3*c*l*u^3 + 6*B^5*a^3*l*u^4 - 8*B^5*a^3*l*u^3*x^2 - 2*B^5*a^3*p5*u^4 - 12*B^5*a^3*p7*u^3*x - 7*B^5*a^2*c^2*u^4 - 4*B^5*a^2*c*d*u^4 - 2*B^5*a^2*c*l^2*u^4 - 6*B^5*a^2*c*p6*u^5 - 2*B^5*a^2*c*p8*u^3 + 4*B^5*a^2*c*u^5 + 24*B^5*a^2*c*u^4*x^2 + 16*B^5*a^2*d^2*u^4 + 4*B^5*a^2*d*u^5 - 32*B^5*a^2*d*u^4*x^2 + 16*B^5*a^2*f*u^4*x + B^5*a*c^2*l*u^5 + 4*B^5*c^3*u^6 + 8*B^5*c^2*d*u^6 + 16*B^5*c^2*u^6*x^2 - 3*B^4*D*a^4*u + 4*B^4*D*a^3*l*u^2 - 8*B^4*D*a^2*c*u^3 - 12*B^4*D*a^2*d*u^3 - B^4*D*a^2*l^2*u^3 - 8*B^4*D*a^2*p6*u^4 + 8*B^4*D*a^2*u^4 + 20*B^4*D*a^2*u^3*x^2 - 2*B^4*D*a*c*l*u^4 + 11*B^4*D*c^2*u^5 - 8*B^4*D*c*d*u^5 + 4*B^4*D*c*p8*u^4 - 16*B^4*D*c*u^5*x^2 + 20*B^4*E*a^2*u^3*x - 4*B^4*F*a^2*u^3 + 4*B^4*F*c*u^5 - 28*B^4*Y*a^4*u*x + 8*B^4*Y*a^3*l*u^2*x + 6*B^4*Y*a^3*p7*u^2 - 28*B^4*Y*a^2*c*u^3*x + 104*B^4*Y*a^2*d*u^3*x - 8*B^4*Y*a^2*f*u^3 + 16*B^4*Y*a^2*p6*u^4*x - 4*B^4*Y*a^2*u^4*x - 80*B^4*Y*a^2*u^3*x^3 + 4*B^4*Y*a*c*l*u^4*x - 32*B^4*Y*c*d*u^5*x - 8*B^4*Y*c*f*u^5 - 8*B^4*Y*c*p8*u^4*x + 7*B^3*D^2*a^2*u^2 - 2*B^3*D^2*a*l*u^3 + 18*B^3*D^2*c*u^4 - 16*B^3*D^2*d*u^4 + 32*B^3*D^2*u^4*x^2 - 32*B^3*D*E*u^4*x + 4*B^3*D*F*u^4 - 88*B^3*D*Y*a^2*u^2*x + 8*B^3*D*Y*a*l*u^3*x + 6*B^3*D*Y*a*p7*u^3 - 52*B^3*D*Y*c*u^4*x + 80*B^3*D*Y*d*u^4*x - 8*B^3*D*Y*f*u^4 - 32*B^3*D*Y*u^4*x^3 + 4*B^3*E^2*u^4 - 6*B^3*E*Y*a^2*u^2 + 18*B^3*E*Y*c*u^4 - 16*B^3*E*Y*d*u^4 + 32*B^3*E*Y*u^4*x^2 - 8*B^3*F*Y*u^4*x + 3*B^3*Y^2*a^4 - 4*B^3*Y^2*a^3*l*u + 8*B^3*Y^2*a^2*c*u^2 - 32*B^3*Y^2*a^2*d*u^2 + B^3*Y^2*a^2*l^2*u^2 - 12*B^3*Y^2*a^2*p6*u^3 + 4*B^3*Y^2*a^2*u^3 + 168*B^3*Y^2*a^2*u^2*x^2 - B^3*Y^2*a*c*l*u^3 - 8*B^3*Y^2*a*l*u^3*x^2 - 12*B^3*Y^2*a*p7*u^3*x + 9*B^3*Y^2*c^2*u^4 - 20*B^3*Y^2*c*d*u^4 + 6*B^3*Y^2*c*p8*u^3 - 8*B^3*Y^2*c*u^4*x^2 + 16*B^3*Y^2*d^2*u^4 - 32*B^3*Y^2*d*u^4*x^2 + 16*B^3*Y^2*f*u^4*x + 11*B^2*D^3*u^3 - 132*B^2*D^2*Y*u^3*x + 34*B^2*D*E*Y*u^3 + 22*B^2*D*Y^2*a^2*u - 4*B^2*D*Y^2*a*l*u^2 + 36*B^2*D*Y^2*c*u^3 - 76*B^2*D*Y^2*d*u^3 + 244*B^2*D*Y^2*u^3*x^2 - 68*B^2*E*Y^2*u^3*x + 4*B^2*F*Y^2*u^3 - 56*B^2*Y^3*a^2*u*x + 8*B^2*Y^3*a*l*u^2*x + 6*B^2*Y^3*a*p7*u^2 - 28*B^2*Y^3*c*u^3*x + 104*B^2*Y^3*d*u^3*x - 8*B^2*Y^3*f*u^3 - 80*B^2*Y^3*u^3*x^3 + 51*B*D^2*Y^2*u^2 - 184*B*D*Y^3*u^2*x + 18*B*E*Y^3*u^2 + 3*B*Y^4*a^2 - 2*B*Y^4*a*l*u + 6*B*Y^4*c*u^2 - 28*B*Y^4*d*u^2 + 108*B*Y^4*u^2*x^2 + 25*D*Y^4*u - 28*Y^5*u*x


theorem pole {L : Type} [Field L] (a c l p5 p6 p7 p8 u Y x d f D E F B : L) :
    B^6*full a c l p5 p6 p7 p8 u Y 1 x d f
      (vw D Y c u x) (pw D E Y c d u x) (qw D E F Y c d f u x)=
    (B*Y)^6+B*(rest B (B*D) (B*E) (B*F) (B*Y) a c d f l p5 p6 p7 p8 u x) := by
  unfold full vw pw qw rest
  ring

end QSR.Integration.Ord.AxisField.Lower.Time0t
