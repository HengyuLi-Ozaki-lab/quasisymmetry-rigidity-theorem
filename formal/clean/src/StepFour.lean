import StepRecover
import StepDensity

/-! The four scalar curl conditions determined by the normalized data alone. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged
open QSR.Target QSR.LocalJet
open private conv_match from Division

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    {h : Ready u m} {pin : Pivot.PinneyCase m} {r : Remaining}
    {l : Fin 5 → ℝ} {F V G : ℝ → Jets}

theorem fields_low (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining)
    (l z : Fin 5 → ℝ) (s : ℝ) (n : ℕ) (hn : n ≤ 3) (j : ℕ) :
    fields h pin r l s n j = fields h pin r z s n j := by
  unfold fields field3
  apply conv_match _ (fun _ _ _ => rfl)
  intro i hi b
  simp only [Body.num,Pi.add_apply]
  congr 1
  apply conv_match _ _ (fun _ _ _ => rfl)
  intro t ht q
  simp [fluxI,form,show t ≠ 4 by omega]

theorem trial_four (a : Measured h pin r l F V G) (z : Fin 5 → ℝ) :
    Trial 2 (atTime h pin) (chart (normalized m r) z) F V G :=
  ⟨fun s => density_change ((measured_four a).test s) z,a.diff,a.vel⟩

def fourth (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) : Jets3 :=
  extend 2 (atTime h pin) (chart (normalized m r) 0)
    (positions m r) (velocities h pin r) (fields h pin r 0)

def residual (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining)
    (s : ℝ) (j : ℕ) : ℝ :=
  let D := fourth h pin r
  curl 2 (atTime h pin s) (D.pos s) (D.mag s) j - curlTarget (normalized m r) 3 j

def VanishFour (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) : Prop :=
  ∀ s j, j ≤ 3 → residual h pin r s j = 0

def TestFour (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) : Prop :=
  ∀ (z : Fin 5 → ℝ) (X Y Z : ℝ → Jets),
    Trial 2 (atTime h pin) (chart (normalized m r) z) X Y Z →
    (∀ s n, n ≤ 3 → ∀ j, X s n j = positions m r s n j) →
    Agrees 2 (fourth h pin r) X Y Z ∧
      ∀ s j, j ≤ 3 → curl 2 (atTime h pin s) (X s) (Z s) j = curlTarget (normalized m r) 3 j

theorem fourth_agrees (a : Measured h pin r l F V G) (e : MatchThree h pin r l F V G) :
    Agrees 2 (fourth h pin r) F V G := by
  refine recover_from_low (trial_four a 0) ?_
  intro s n hn j
  obtain ⟨ef,ev,eg⟩ := e s n hn j
  exact ⟨ef,ev,eg.trans (fields_low h pin r l 0 s n hn j)⟩

theorem fourth_vanish (a : Measured h pin r l F V G) (e : MatchThree h pin r l F V G) :
    VanishFour h pin r := by
  intro s j hj
  exact sub_eq_zero.mpr ((curl_agrees (fourth_agrees a e) s (atTime h pin s) j).trans
    ((a.laws s).curlEq 3 (by decide) le_rfl j hj))

theorem fourth_test (a : Measured h pin r l F V G) (e : MatchThree h pin r l F V G) :
    TestFour h pin r := by
  intro z X Y Z t lo
  obtain ⟨eq,eqc⟩ := uniqueness (trial_four a z) t
    (fun s n hn j => (e s n hn j).1.trans (lo s n hn j).symm)
  constructor
  · intro s n hn j
    obtain ⟨x,y,b⟩ := fourth_agrees a e s n hn j
    obtain ⟨f,v,g⟩ := eq s n hn j
    exact ⟨x.trans f,y.trans v,b.trans g⟩
  · intro s j hj
    exact (eqc s j).symm.trans ((a.laws s).curlEq 3 (by decide) le_rfl j hj)

end QSR.Integration.Ord.Lead.Perm.Body.Step
