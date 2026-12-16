import BodyStepBase
import BodyStages

noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged
open QSR.Target QSR.LocalJet

def chart (w : Params ℝ ℝ) (l : Fin 5 → ℝ) : Data where
  mass := mass w l
  flux := fluxI w l
  mass_one := by simp [mass,density,term,form]
  flux_one := by simp [fluxI,current,density,term,form,ψ]
  mass_out := by intro j hj; simp [mass,density,term,form,hj]
  flux_out := (current_low w l (by decide : 4 ≤ 4)).axis
  rad := conv (· * ·) (mass w l) (radialTarget w)
  pair := conv (· * ·) (mass w l) (strengthPair w)
  vol := mass w l
  rot := curlTarget w

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    {h : Ready u m} {pin : Pivot.PinneyCase m} {r : Remaining}
    {l : Fin 5 → ℝ} {F V G : ℝ → Jets}

theorem measured_four (a : Measured h pin r l F V G) :
    Trial 2 (atTime h pin) (chart (normalized m r) l) F V G := by
  refine ⟨?_, a.diff, a.vel⟩
  intro s
  have b := a.laws s
  exact ⟨a.origin s,a.left s,a.right s,a.base s,fun n _ => a.pos s n,fun n _ => a.velout s n,
    b.support,fun n hn j _ => b.field n hn j,b.radialEq 4 (by decide) le_rfl,
    b.pairEq 4 (by decide) le_rfl,b.volumeEq 3 (by decide) le_rfl,
    b.curlEq 3 (by decide) le_rfl 1 (by decide)⟩

end QSR.Integration.Ord.Lead.Perm.Body.Step
