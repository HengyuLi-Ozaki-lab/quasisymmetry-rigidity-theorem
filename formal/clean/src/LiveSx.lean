import FiveReal
noncomputable section
namespace QSR.Integration.LiveSx
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor Ord.Lead.Perm.Body
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar}

structure Record (m : Mark Ω B Ψ) (r : Remaining) {l : Fin 5 → ℝ}
    (t : Step.Tape (m.params r) l) (α : ℝ) (F V Z : m.interval → Jets) : Prop where
  raw : ∀ s, Step.Raw t α (F s) (V s) (Z s)
  lowR : Agree 4 t.R (radialTarget (m.params r))
  zero : ∀ s j, F s 0 j=0
  left : ∀ s, F s 1 0=(0,1/(m.params r).k s,(m.params r).k s*(m.params r).S s)
  right : ∀ s, F s 1 1=(0,0,(m.params r).k s)
  vel : ∀ s, V s = arc (m.params r) F s
  rot : ∀ s n j, 1 ≤ n → n ≤ 3 → j ≤ n →
    conv dot (dX (Z s)) (dY (F s)) n j-conv dot (dY (Z s)) (dX (F s)) n j =
      curlTarget (m.params r) n j
  outF : ∀ s n j, n<j → F s n j=0
  outV : ∀ s n j, n<j → V s n j=0
  outZ : ∀ s n j, n<j → Z s n j=0

def Measured (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
  ∃ (l : Fin 5 → ℝ) (t : Step.Tape (m.params r) l) (α : ℝ) (F V Z : m.interval → Jets),
    Record m r t α F V Z

end QSR.Integration.LiveSx
