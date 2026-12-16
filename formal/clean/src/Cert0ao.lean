import Ops0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0ao
open Time0t
set_option maxHeartbeats 190000000
set_option maxRecDepth 95000
variable {F : Type} [CommRing F]

noncomputable def first (Y a l p7 r z : F) :=
  24*Y*a*p7-4*a^2*l^2-4*a*l*z+12*r*z+19*z^2

noncomputable def second (Y a c l p5 p6 p7 p8 r z u : F) :=
  -48*Y*a*c*p7+48*a^3*l-16*a^3*p5-8*a^2*c*l^2+48*a^2*c*p6*u-96*a^2*c*u-
  32*a^2*p6*r-64*a^2*p6*z+32*a^2*r+80*a^2*z+8*a*c*l*r+16*a*c*l*z-
  48*c^2*p8*u+16*c*p8*r+32*c*p8*z-18*c*z^2


noncomputable def trimmed (a c l p5 p6 p7 p8 u Y x d f Q1 Q2 Q3 : F) :=
  3*Q1^3 - 2*Q1^2*Y^2 + 2*Q1^2*Y*x + 15*Q1^2*a^2 - 2*Q1^2*a*l*u + Q1^2*c*u^2 + 10*Q1*Q2*Y - 8*Q1*Q2*x + 4*Q1*Q3 - 12*Q1*Y^2*a^2 - 80*Q1*Y*a^2*x + 6*Q1*Y*a*p7*u^2 - 3*Q1*a^4 + 4*Q1*a^3*l*u - 38*Q1*a^2*c*u^2 - 28*Q1*a^2*d - Q1*a^2*l^2*u^2 - 8*Q1*a^2*p6*u^3 + 8*Q1*a^2*u^3 + 44*Q1*a^2*x^2 + 2*Q1*a*c*l*u^3 + 4*Q1*c*p8*u^3 + 4*Q2^2 + 2*Q2*Y*a^2 + 12*Q2*a^2*x - 4*Q3*a^2 + 64*Y^3*a^2*x + 6*Y^2*a^4 - 8*Y^2*a^3*l*u + 28*Y^2*a^2*c*u^2 - 8*Y^2*a^2*d + 2*Y^2*a^2*l^2*u^2 - 4*Y^2*a^2*p6*u^3 - 4*Y^2*a^2*u^3 - 56*Y^2*a^2*x^2 + Y^2*a*c*l*u^3 + 2*Y^2*c*p8*u^3 - 34*Y*a^4*x + 16*Y*a^3*l*u*x + 6*Y*a^3*p7*u^2 + 32*Y*a^2*c*u^2*x + 72*Y*a^2*d*x - 16*Y*a^2*f*u^3 - 2*Y*a^2*l^2*u^2*x + 12*Y*a^2*u^3*x + 8*Y*a^2*x^3 - 6*Y*a*c*p7*u^4 + a^6 - 2*a^5*l*u + 5*a^4*c*u^2 - 4*a^4*d + a^4*l^2*u^2 + 4*a^4*p6*u^3 - 8*a^4*u^3 + 60*a^4*x^2 - a^3*c*l*u^3 + 6*a^3*l*u^4 - 8*a^3*l*u*x^2 - 2*a^3*p5*u^4 - 12*a^3*p7*u^2*x + 16*a^2*c^2*u^4 + 32*a^2*c*d*u^2 - a^2*c*l^2*u^4 + 2*a^2*c*p6*u^5 - 2*a^2*c*p8*u^3 - 4*a^2*c*u^5 - 28*a^2*c*u^2*x^2 + 16*a^2*d^2 + 4*a^2*d*u^3 - 32*a^2*d*x^2 + 16*a^2*f*u^3*x + a*c^2*l*u^5 - 4*c^2*p8*u^5

theorem normalized {L : Type} [Field L] (a c l p5 p6 p7 p8 u Y x d f Q1 Q2 Q3 : L) :
    full a c l p5 p6 p7 p8 u Y 1 x d f Q1 Q2 Q3 =
    trimmed a c l p5 p6 p7 p8 u Y (u*x) (u^2*d) f Q1 (u*Q2) (u^2*Q3) := by
  unfold full trimmed
  ring

theorem cert {L : Type} [Field L] [CharZero L] (a c l p5 p6 p7 p8 u Y r z f : L) :
    let G := r + 3*z/2 - 2*c*u
    8 * trimmed a c l p5 p6 p7 p8 u Y Y (u*G-2*Y^2) f
      (a^2+u*z/2) (-2*a^2*Y+u*Y*z/2)
      (-2*a^2*G*u+8*a^2*Y^2+(G*z*u^2-Y^2*z*u)/2) =
    u^2*(4*a^2*z^2 + u*(z*first Y a l p7 r z + u*second Y a c l p5 p6 p7 p8 r z u)) +
    4*(32*Y^2*a^2+32*a^4+32*a^2*c*u^2-8*a^2*p6*u^3-32*a^2*r*u-
      28*a^2*u*z+2*a*c*l*u^3+4*c*p8*u^3+u^2*z^2)*(Y^2-((r+z)*u-c*u^2-a^2)) := by
  dsimp only [trimmed,first,second]
  ring

end QSR.Integration.Ord.AxisField.Lower.Finite0ao
