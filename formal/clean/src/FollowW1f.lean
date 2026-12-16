import CalcW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 190000
attribute [local instance] czW1f
def vf1 (u C y : K) := C*u^3/4+C*u+u*(y-3)
def wf1 (u C y z : K) := -3*C*u^5/4+C*u^3*(3*y/4-21/4)+C*u*(3*y-9)-3*u^5/8+u*(-9*y+z+18)
def rf1 (u C y z t : K) := 105*C*u^7/32+C*u^5*(249/8-9*y/2)+C*u^3*(3*y^2/4-63*y/2+z+369/4)+C*u*(3*y^2-54*y+4*z+81)+15*u^7/8+u^5*(33/4-9*y/4)-30*u^3+u*(t-9*y^2+108*y-12*z-192)
def yf1 (u C : K) := -C*u^2/4+1
def zf1 (u C : K) := 3*C*u^2/4+u^2/2-1
def tf1 (u C : K) := 5*C*u^4/8-2*C*u^2+3*u^4/8-5*u^2/2+5

variable {s u C y z t : K}
theorem followW1f (eq : u^2*(C^2+4*C+2)=8)
    (du : Df s u=u*C*(1+u^2/4)) (dc : Df s C= -C*(C+2))
    (dy : Df s y=y+z-2*y^2) (dz : Df s z=2*z+t-3*y*z) :
    Df s (vf1 u C y)=wf1 u C y z+(4-2*y)*vf1 u C y ∧
    Df s (wf1 u C y z)=rf1 u C y z t+(5-3*y)*wf1 u C y z ∧
    Df s (yf1 u C)=yf1 u C+zf1 u C-2*(yf1 u C)^2 ∧
    Df s (zf1 u C)=2*zf1 u C+tf1 u C-3*yf1 u C*zf1 u C := by
  unfold vf1 wf1 rf1 yf1 zf1 tf1
  simp only [dadd1f,dsub1f,dmul1f,dpow1f,done1f,dneg1f,dconst1f,dnum2f,dnum3f,dnum4f,dnum5f,dnum6f,dnum8f,dnum9f,dnum12f,dnum16f,dnum20f,dnum24f,dnum26f,dnum40f,dnum48f,dnum52f,dnum59f,dnum72f,dnum88f,dnum21f,dnum18f,ddiv2f,ddiv4f,ddiv8f,ddiv16f,Nat.cast_ofNat,show 2-1=1 by decide,show 3-1=2 by decide,show 4-1=3 by decide,show 5-1=4 by decide,pow_one,du,dc,dy,dz]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (3*u^3/16+3*u/4)*eq
  · linear_combination (-15*u^5/16+u^3*(9*y/16-111/16)+u*(9*y/4-51/4))*eq
  · linear_combination (-1/4)*eq
  · linear_combination (3/4-3*u^2/16)*eq

end QSR.Integration.Ord.AxisField.Lower
