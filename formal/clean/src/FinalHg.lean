import CloseAHg
import CloseBHg
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHg
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}
variable {r : Remaining}

theorem exclude0 (s : FastTc.Seven h r O w x t) (rows : FieldRows h r)
    (xi : Bound0y.tag m r = 52/9) (p : CommonTD.H2 m r = -320/27) : False :=
  FastHhA.noSeven rows s (FastHgA.pin s rows xi p)

theorem exclude1 (s : FastTc.Seven h r O w x t) (rows : FieldRows h r)
    (xi : Bound0y.tag m r = -7796/583) (p : CommonTD.H2 m r = -3842240/339889) : False :=
  FastHhB.noSeven rows s (FastHgB.pin s rows xi p)

end QSR.Integration.Ord.AxisField.Lower.FastHg
