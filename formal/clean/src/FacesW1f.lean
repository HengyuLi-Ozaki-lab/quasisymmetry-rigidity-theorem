import FollowW1f
import FormsW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem facesW1f (u C y z t : K) (eq : u^2*(C^2+4*C+2)=8) :
    let v := vf1 u C y
    let w := wf1 u C y z
    let r := rf1 u C y z t
    let b := y-yf1 u C
    let Δ := (y+z-2*y^2) - (yf1 u C+zf1 u C-2*(yf1 u C)^2)
    Pf1 u v w y z = 2*(4+u^2)*(Δ-(2+u^2/4*C)*b+3*b^2) ∧
    Hf1 u v w r y z t-3/4*u*C*Pf1 u v w y z=6*u*C*(1+u^2/4)*b^2 := by
  intro v w r b Δ
  unfold Pf1 Hf1 v w r b Δ vf1 wf1 rf1 yf1 zf1
  constructor
  · linear_combination (-3*u^4/8-u^2+2)*eq
  · linear_combination (-3*C*u^5/16-9*C*u^3/8-3*C*u/2+15*u^5/8+u^3*(105/8-21*y/8)+u*(45/2-21*y/2))*eq

end QSR.Integration.Ord.AxisField.Lower
