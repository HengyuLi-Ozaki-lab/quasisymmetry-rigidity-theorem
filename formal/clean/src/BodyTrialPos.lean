import BodyTrialCoeff2
import BodyTrialCoeff3

/-! Differentiability of the entire zero-extended candidate on the normalized
arclength axis. The field and compatibility equations are separate checks. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet

set_option maxHeartbeats 2500000

theorem trial_outF (c M t : ℝ) (q : Cubic.Params) (u v : ℝ) (n j : ℕ) (h : n < j) :
    trialF c M t q u v n j = 0 := by
  unfold trialF
  split <;> first | rfl | omega

theorem trial_outD (c M t : ℝ) (q : Cubic.Params) (u v : ℝ) (n j : ℕ) (h : n < j) :
    trialD c M t q u v n j = 0 := by
  unfold trialD
  split <;> first | rfl | omega

variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem trial_rate (pin : Pivot.PinneyCase m) (q : Cubic.Params) (s : ℝ) (n j : ℕ) :
    HasDerivAt (fun z => trialF (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) q
      (Pivot.X m z) (Pivot.Y m z) n j)
      (trialD (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) q (Pivot.X m s) (Pivot.Y m s) n j) s := by
  rcases n with _ | (_ | (_ | (_ | n)))
  · exact hasDerivAt_const s (0:Triple)
  · rcases j with _ | (_ | j)
    · exact hasDerivAt_const s eU
    · exact hasDerivAt_const s eV
    · exact hasDerivAt_const s (0:Triple)
  · rcases j with _ | (_ | (_ | j))
    · exact trial20 pin q s
    · exact trial21 pin q s
    · exact trial22 pin q s
    · exact hasDerivAt_const s (0:Triple)
  · rcases j with _ | (_ | (_ | (_ | j)))
    · exact trial30 pin q s
    · exact trial31 pin q s
    · exact trial32 pin q s
    · exact trial33 pin q s
    · exact hasDerivAt_const s (0:Triple)
  · exact hasDerivAt_const s (0:Triple)

end QSR.Integration.Ord.Lead.Perm.Body
