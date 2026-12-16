import ForceW1f
import FacesW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

def lf1 (a b k j u C y z : K) := Lf1 a b k j u (vf1 u C y) (wf1 u C y z) y z
def Sf1 (a b k j u C y z t : K) :=
  Gf1 a b k j u (vf1 u C y) (wf1 u C y z) (rf1 u C y z t) y z t -
    9/2*a*u*C*lf1 a b k j u C y z

theorem responseW1f (a b k j u C : K) (eq : u^2*(C^2+4*C+2)=8) :
    Sf1 a b k j u C (yf1 u C) (zf1 u C) (tf1 u C) =
    12*a*Ff1 a (a*j*k^2) ((a*j^2+b)*k^4) u C := by
  have v : vf1 u C (yf1 u C) = u*(C-2) := by unfold vf1 yf1; ring
  have w : wf1 u C (yf1 u C) (zf1 u C) = u*(3*C*u^2-12*C+u^2+4)/2 := by
    unfold wf1 yf1 zf1
    linear_combination (-3*u^3/16-3*u/4)*eq
  have r : rf1 u C (yf1 u C) (zf1 u C) (tf1 u C) = -u*(59*C*u^2-52*C+26*u^2-88)/2 := by
    unfold rf1 yf1 zf1 tf1
    linear_combination (3*C*u^5/64+3*C*u^3/16+15*u^5/16+111*u^3/16+15*u)*eq
  unfold Sf1 lf1
  rw [v,w,r]
  unfold Gf1 Lf1 Ff1 yf1 zf1 tf1
  linear_combination (C^2*u^2*(-3*a^2*j^2*k^4-3*a^2-3*a*b*k^4)-12*C*a^2*j*k^2*u+C*u^2*(-9*a^2*j^2*k^4-15*a^2-9*a*b*k^4)-24*a^2*j^2*k^4+48*a^2*j*k^2*u-20*a^2-24*a*b*k^4+u^2*(-33*a^2*j^2*k^4/2-37*a^2/2-33*a*b*k^4/2))*eq

end QSR.Integration.Ord.AxisField.Lower
