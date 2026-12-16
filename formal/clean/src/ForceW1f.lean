import CalcW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 190000
attribute [local instance] czW1f
def Af1 (a k u C : K) := 72*a*k*u*C*(1+u^2/4)
def Ff1 (a J H u C : K) := (C+2)^3*u^2*(J*u+u^2/4*((C+1)*H+(C+3)*a))
def Xf1 (a J H u C : K) := C*H+C*(C+3)*J*u+(3*C+8)*a

theorem forceW1f {a k u C J H s : K} (eq : u^2*(C^2+4*C+2)=8)
    (du : Df s u=u*C*(1+u^2/4)) (dc : Df s C= -C*(C+2)) (dk : Df s k=k)
    (da : Df s a=0) (dJ : Df s J=2*J+a*u) (dH : Df s H=4*H+2*J*u) :
    Df s (Af1 a k u C)=(3*(u^2/4*C)-1)*Af1 a k u C ∧
    Df s (Ff1 a J H u C)-(4+4*(u^2/4*C))*Ff1 a J H u C =
      -((C+2)^3*u^4/4)*Xf1 a J H u C ∧
    Df s (Xf1 a J H u C)-(2-C)*Xf1 a J H u C =
      -((C+2)^3*u^2/8)*(C*J*u+4*a) := by
  unfold Af1 Ff1 Xf1
  simp only [dadd1f,dsub1f,dmul1f,dpow1f,done1f,dneg1f,dconst1f,dnum2f,dnum3f,dnum4f,dnum5f,dnum6f,dnum8f,dnum9f,dnum12f,dnum16f,dnum20f,dnum24f,dnum26f,dnum40f,dnum48f,dnum52f,dnum59f,dnum72f,dnum88f,dnum21f,dnum18f,ddiv2f,ddiv4f,ddiv8f,ddiv16f,Nat.cast_ofNat,show 2-1=1 by decide,show 3-1=2 by decide,show 4-1=3 by decide,show 5-1=4 by decide,pow_one,du,dc,dk,da,dJ,dH]
  refine ⟨?_,?_,?_⟩
  · ring
  · linear_combination (C^3*J*u^3/4+3*C^2*J*u^3/2+3*C*J*u^3+2*J*u^3)*eq
  · linear_combination (C^2*J*u/8+C*J*u/2+C*a/2+2*a)*eq

end QSR.Integration.Ord.AxisField.Lower
