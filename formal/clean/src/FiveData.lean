import FiveWeight
import FiveSliceEq
import FiveProfile

/-! The same three scalar series are used at every point of the moving
chart. No high coefficient of these series is specified in advance. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open QSR.Target QSR.LocalJet QSR.Physical

namespace Step
variable {ι ι' : Type*} {d : Params ℝ ι} {l : Fin 5 → ℝ}

structure Tape (d : Params ℝ ι) (l : Fin 5 → ℝ) where
  U : Form
  W : Form
  R : Form
  lowM : Agree 4 U (mass d l)
  lowI : Agree 4 W (fluxI d l)

def unweight (ρ a : ℝ) (F : Form) : Form := fun n j => F n j / (a*ρ^j)

theorem restore (p : AtPoint) {a : ℝ} (ha : a ≠ 0) (F : Form) :
    p.weight a (unweight p.ρ a F) = F := by
  funext n j
  exact mul_div_cancel₀ _ (mul_ne_zero ha (pow_ne_zero _ p.ρ_ne))

def dataOf (w : Params ℝ ι') (ρ f δ : ℝ) (t : Tape d l) (a : ℝ) : Data where
  mass := unweight ρ 1 t.U
  flux := unweight ρ 1 t.W
  mass_one := by simp [unweight,t.lowM 0 (by decide),mass,density,term,form]
  flux_one := by simp [unweight,t.lowI 0 (by decide),fluxI,current,density,term,form,ψ]
  mass_out := by
    intro j hj
    simp [unweight,t.lowM 0 (by decide),mass,density,term,form,hj]
  flux_out := by
    intro j hj
    simp [unweight,t.lowI 0 (by decide),fluxI,current,density,term,form,ψ,hj]
  rad := conv (· * ·) (unweight ρ 1 t.U) (unweight ρ (1/f) t.R)
  pair := conv (· * ·) (unweight ρ 1 t.U) (strengthPair w)
  vol := unweight ρ 1 t.U
  rot := fun _ => target4 w (dividedForm ρ l) (a/δ^3)

theorem data_low {p : AtPoint} {w : Params ℝ ι'} (z : Scaled p d w) (t : Tape d l) (a : ℝ) :
    let D := dataOf w p.ρ p.f p.δ t a
    Agree 4 D.mass (mass w (dividedForm p.ρ l)) ∧
    Agree 4 D.flux (fluxI w (dividedForm p.ρ l)) := by
  constructor
  · intro n hn j
    apply p.cancel one_ne_zero
    dsimp only [dataOf]
    rw [restore p one_ne_zero,z.mass_eq]
    exact t.lowM n hn j
  · intro n hn j
    apply p.cancel one_ne_zero
    dsimp only [dataOf]
    rw [restore p one_ne_zero,z.flux_eq]
    exact t.lowI n hn j

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
  {c q e s : ℝ} {P C : ℝ → ℝ} {H : ι → Jets} {F : Physical.Z → V} {A : Axes} {i : ι}

def readTape (g : SectionData Ω B u p Ψ d l H c q e P C i s A F)
    (fixed : Moving.Fixed B q F s) : Tape d l where
  U := Moving.massAt F 0
  W := Moving.minorAt B q F 0
  R := coeff (ray B q F 0)
  lowM := by rw [← fixed.sameM]; exact g.massJet
  lowI := by rw [← fixed.sameI]; exact g.fluxJet

end Step
end QSR.Integration.Ord.Lead.Perm.Body
