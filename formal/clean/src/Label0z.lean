import Final0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Label0z
open QSR.Target QSR.LocalJet
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar}

def F (m : Mark Ω B Ψ) (r : Remaining) : ℝ :=
  r.f₃ 0-r.f₃ 2*m.b/m.a-3*r.m₂ 0+3*r.m₂ 2*m.b/m.a

def M (m : Mark Ω B Ψ) (r : Remaining) : ℝ :=
  2*r.m₂ 0+2*r.m₂ 2*m.b/m.a-m.b*(r.K₀-m.lam)

def D (m : Mark Ω B Ψ) (r : Remaining) : ℝ :=
  r.f₃ 1-3*r.m₂ 1-(m.b/m.a)*r.f₃ 3

end QSR.Integration.Ord.AxisField.Lower.Label0z
