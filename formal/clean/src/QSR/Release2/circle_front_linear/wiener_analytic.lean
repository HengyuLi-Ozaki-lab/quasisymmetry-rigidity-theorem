import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

noncomputable section
namespace QSR.WienerAnalytic
open scoped ContDiff
variable {X Y A : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The coefficient of the deformed div--curl operator, including its sign in
the left-inverse reconstruction. Assembly is linear in the inverse Jacobian. -/
def defect (grad : X →L[ℂ] A) (assemble : A →L[ℂ] (X →L[ℂ] Y)) (L : Y →L[ℂ] X)
    (v : X) : X →L[ℂ] X :=
  L.comp (assemble (1-Ring.inverse (1+grad v)))

def data (grad : X →L[ℂ] A) (push : A →L[ℂ] Y) (L : Y →L[ℂ] X)
    (mean : X) (v : X) : X := mean+L (push (1+grad v))

def field (grad : X →L[ℂ] A) (assemble : A →L[ℂ] (X →L[ℂ] Y)) (push : A →L[ℂ] Y)
    (L : Y →L[ℂ] X) (mean : X) (v : X) : X :=
  Ring.inverse (1-defect grad assemble L v) (data grad push L mean v)

theorem reconstruction_holomorphic (grad : X →L[ℂ] A) (assemble : A →L[ℂ] (X →L[ℂ] Y))
    (push : A →L[ℂ] Y) (L : Y →L[ℂ] X) (mean : X) :
    defect grad assemble L 0=0 ∧ AnalyticAt ℂ (defect grad assemble L) 0 ∧
    AnalyticAt ℂ (data grad push L mean) 0 ∧ AnalyticAt ℂ (field grad assemble push L mean) 0 := by
  have zero : defect grad assemble L 0=0 := by simp [defect, Ring.inverse_one]
  have inv : AnalyticAt ℂ (fun v : X => Ring.inverse (1+grad v)) 0 := by
    have atzero : AnalyticAt ℂ (fun a : A => Ring.inverse (1-a)) (-(grad 0)) := by
      simpa only [map_zero,neg_zero] using analyticAt_inverse_one_sub ℂ A
    have op := atzero.comp (x := (0:X)) ((grad.analyticAt 0).neg)
    simpa [Function.comp_def] using op
  have sa : ContDiffAt ℂ ω (fun v : X => assemble (1-Ring.inverse (1+grad v))) 0 :=
    assemble.contDiff.contDiffAt.comp (x := (0:X)) (contDiffAt_const.sub inv.contDiffAt)
  have sm : ContDiffAt ℂ ω (defect grad assemble L) 0 := contDiffAt_const.clm_comp sa
  have sg : ContDiffAt ℂ ω (data grad push L mean) 0 :=
    contDiffAt_const.add (L.contDiff.contDiffAt.comp _ (push.contDiff.contDiffAt.comp _
      (contDiffAt_const.add grad.contDiff.contDiffAt)))
  have ii : AnalyticAt ℂ (fun a : X →L[ℂ] X => Ring.inverse (1-a)) (defect grad assemble L 0) := by
    rw [zero]
    exact analyticAt_inverse_one_sub ℂ _
  exact ⟨zero,sm.analyticAt,sg.analyticAt,((ii.comp sm.analyticAt).contDiffAt.clm_apply sg).analyticAt⟩

omit [CompleteSpace A] in
/-- Identification of the actual Hodge solution at any displacement inside
the Neumann ball, independently of a time analyticity assumption. -/
theorem physical_reconstruction (grad : X →L[ℂ] A) (assemble : A →L[ℂ] (X →L[ℂ] Y))
    (push : A →L[ℂ] Y) (L : Y →L[ℂ] X) (mean v F : X)
    (small : ‖defect grad assemble L v‖<1)
    (hodge : (1-defect grad assemble L v) F = data grad push L mean v) :
    F=field grad assemble push L mean v := by
  have unit : IsUnit (1-defect grad assemble L v) := (Units.oneSub _ small).isUnit
  have inv := Ring.inverse_mul_cancel _ unit
  unfold field
  rw [← hodge]
  exact (congrArg (fun e : X →L[ℂ] X => e F) inv).symm

#print axioms reconstruction_holomorphic
#print axioms physical_reconstruction
end QSR.WienerAnalytic
