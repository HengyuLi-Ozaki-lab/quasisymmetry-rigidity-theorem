import SevenGr
import Final0am
noncomputable section
namespace QSR.Integration.LiveSx.StepGp.UpperGr
open QSR.Target QSR.LocalJet
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {C : ℝ}

theorem impossible (g : Rings m r C) (meas : Measured m r)
    (q : r.p₂ 1 = 0) (d : r.p₂ 0 - m.b*r.p₂ 2/m.a=1) : False := by
  obtain ⟨h,y⟩ := seed g meas q d
  exact exclude h y

end QSR.Integration.LiveSx.StepGp.UpperGr
