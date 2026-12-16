import Assembly100
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

/-- Constant coefficient of PM/E on the actual chart. -/
noncomputable def j103 {F : Type} [Field F] (b t g : F) : F :=
  -2*b*t-b+2*g*t-g+t^2-t-1

/-- Constant coefficient of gP(b+t)/E. Keep the product form to avoid
any cancellation of a factor which might specialize to zero. -/
noncomputable def next103 {F : Type} [Field F] (v b t g : F) : F :=
  let p := v-1
  let x := 1+t
  let y := -b+2*g+t
  let z := g
  let tj := -(1+t)*b+t*g
  let bj := -(1+t+2*p)*b
  let gj := -(p+t)*g
  let dj := (-2*t-1)*bj+(-2*b+2*g+2*t-1)*tj+(2*t-1)*gj
  (y-x-z)*(2*b+g*t+2*t*(t+1)) + p*(2*y+z*t+(g+4*t+2)*x)
    -(4*b-3*g)*j103 b t g-(dj+(1-p)*j103 b t g)

def Narrow103 {F : Type} [Field F] (v t g : F) : Prop :=
  let b := v+t+g
  let p := v-1
  (b=0 ∧ t= -1 ∧ p=0 ∧ g=0) ∨
  (b=0 ∧ t=0 ∧ p= -1-g ∧ (g=0 ∨ g= -1)) ∨
  (b= -t ∧ g= -2*t ∧ g≠0 ∧ p= -1)

end QSR.Integration.Ord.AxisField.Lower

