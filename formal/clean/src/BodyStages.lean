import BodyPhysical
import BodySubstitution

/-! Identify every occupied coefficient through degree three, including
the magnetic quotient. The pointwise checks are grouped in TrialIdentities. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.Projection.Gauged

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

def positions (m : Mark Ω B Ψ) (r : Remaining) (s : ℝ) :=
  trialF (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (profile m r) (Pivot.X m s) (Pivot.Y m s)
def rates (m : Mark Ω B Ψ) (r : Remaining) (s : ℝ) :=
  trialD (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (profile m r) (Pivot.X m s) (Pivot.Y m s)
def velocities (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) (s : ℝ) :=
  flow3 (atTime h pin s) (positions m r s) (rates m r s)
def fields (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) (l : Fin 5 → ℝ) (s : ℝ) :=
  field3 (normalized m r)
    (num (atTime h pin s) (normalized m r) l (positions m r s) (velocities h pin r s))

variable {h : Ready u m} {pin : Pivot.PinneyCase m} {r : Remaining}
    {l : Fin 5 → ℝ} {F V G : ℝ → Jets}

def MatchThree (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining)
    (l : Fin 5 → ℝ) (F V G : ℝ → Jets) : Prop :=
  ∀ s n, n ≤ 3 → ∀ j, F s n j = positions m r s n j ∧
    V s n j = velocities h pin r s n j ∧ G s n j = fields h pin r l s n j

theorem match_of_checks (a : Measured h pin r l F V G) (e : Normal m r)
    (test : TrialIdentities) : MatchThree h pin r l F V G := by
  have b : Trial (atTime h pin) (normalized m r) l (positions m r) (velocities h pin r)
      (fields h pin r l) := by
    refine ⟨?_,fun s n _ _ j => (trial_rate pin (profile m r) s n j).differentiableAt,?_⟩
    · intro s
      have z := candidate_test test (atTime h pin s) _ _ l (data3 h pin r e s)
      have x : (atTime h pin s).x^2 = Pivot.X m s :=
        by simp only [atTime,div_pow,Pivot.X,Pivot.U]
      rw [x] at z
      exact z.1
    · intro s n hn _ j
      have dr : deriv (fun z => positions m r z n j) s = rates m r s n j :=
        (trial_rate pin (profile m r) s n j).deriv
      rw [dr]
      exact if_neg (show n ≠ 0 by omega)
  obtain ⟨vl,ht,hu,tail⟩ := compare_low a.trial b (candidate_low a)
  exact compare_order_three a.trial b (candidate_low a) vl ht hu tail

def RawCubic (m : Mark Ω B Ψ) (r : Remaining) :=
  8*m.a^2*r.p₂ 0 = 4*m.a^2 + 4*m.a^2*m.b*m.lam - Pivot.energy m 0*m.lam^2

theorem raw_cubic (z : Cubic.Solved (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (profile m r)) :
    RawCubic m r := by
  have d := z.1
  have a := m.a_ne
  have f := (Pivot.scale_pos m).ne'
  have b : m.b = Pivot.f m ^2/m.a := by rw [Pivot.scale_sq,mul_div_cancel_left₀ _ a]
  have c : Pivot.c m = -(Pivot.orient m*m.a/Pivot.f m^3) := by
    rw [(Pivot.scale_data m).2.1,neg_neg]
  change r.p₂ 0 = Cubic.pressure _ _ _ at d
  unfold Cubic.pressure Pivot.M Pivot.t₀ at d
  rw [c] at d
  unfold RawCubic
  rw [b,d]
  rcases sq_eq_one_iff.mp (Pivot.scale_data m).1 with e|e <;> rw [e] <;> field_simp <;> ring

end QSR.Integration.Ord.Lead.Perm.Body
