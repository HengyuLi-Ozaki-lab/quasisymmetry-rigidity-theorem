import Label0z
import Tag0y
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Strong0aa
open QSR.Target QSR.LocalJet
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar}

def StrongLabels (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
  Label0z.D m r = 0 ∧
  40*(6*Label0z.F m r+3*m.b*r.K₀) - 24*Label0z.M m r +
    (Bound0y.tag m r)^2 -128*Bound0y.tag m r -620 = 0

end QSR.Integration.Ord.AxisField.Lower.Strong0aa
