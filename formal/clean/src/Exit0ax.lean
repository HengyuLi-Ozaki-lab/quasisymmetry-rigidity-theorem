import Start0aw
import Defs0au
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open PackT Taylor0av First0aw Labels0au
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]

structure Strong (a b l K X f0 f2 m0 m2 n w h t : E) : Prop where
  sq : 2*w^2+a*b=0
  hf2 : f2=K*a/8-X^2*a^2/(36*w^2)+5*X*a^2/(72*w^2)+X*a*t/4+
      38*a^2/(9*w^2)+a*l/8-5*a*t/2+4*m2
  hf0 : f0=5*K*w^2/(12*a)+X^2/24+X/3-X*t*w^2/(3*a)+8*m0/3-13/3+
      l*w^2/(12*a)+3*t*w^2/a-4*m2*w^2/(3*a^2)
  hm0 : m0= -K*w^2/a-7*X^2/384-11*X/96+5*X*t*w^2/(16*a)+275/96+
      l*w^2/a-15*t*w^2/(4*a)+2*m2*w^2/a^2
  hn : 2*a*n= -4*K*t*a+5*K*a*l-120*h*a+8*t^2*a-12*t*a*l-3*a*l^2+
      24*t*(X-12)*w^4+(-6*X^2+92*X-168)*a*w^2

def Solved (l : ℕ→E) (X w h t y z : E) : Prop :=
  Strong (l 2) (l 3) (l 4) (l 5) X (l 12) (l 14) (l 9) (l 11) (l 16) w h t ∧
  jRows (l 2*(l 3)^3) ((l 3)^2*h) X (l 3*t) (l 3*l 5) (l 3*l 4) ((l 3)^3*y) ((l 3)^3*z/w)

end QSR.Integration.Ord.AxisField.Lower.Series0ax
