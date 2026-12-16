import TailRAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LastAF
open FaceZ





variable {F : Type} [Field F] [CharZero F] {w x d t : F}

theorem sourceR {a b l p q r : F} (h2 : t^2= -1)
    (hx : x=2/3*w) (hd : d= -(2/3)*(a*b+w^2))
    (hp : 2*p=b*l-8) (hq : q=0) (hr : 2*b*r=a*(b*l-4)) :
    t*formR a b l p q r w x t (t*x) (t*(d+x^2))=4*a*(10*a-a*b*l/3+4*l/9*w^2) := by
  have h2 : t^2+1=0 := by simp [h2]
  rw [hx,hd]
  unfold formR
  linear_combination (-8*a^2*b*l/3 + 16*a^2*p - 24*a^2*t^2 + 8*a^2 - 8*a*b*r - 16*a*l*w^2/9 - 12*a*q*w)*h2 + (-8*a^2)*hp + (12*a*w)*hq + (4*a)*hr

end LastAF
end QSR.Integration.Ord.AxisField.Lower
