import FourTrial
import FourRates
import FourField
import FourSeparate

/-! From pointwise scalar checks to all seven quartic obstructions.
The mixed slot closes the trial. The other curl slots are then forced by
the measured field via the degree-four uniqueness statement. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Four
open QSR.Projection.Gauged QSR.Target QSR.LocalJet

set_option maxHeartbeats 1000000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {h : Ready u m} {pin : Pivot.PinneyCase m}

theorem time_square (h : Ready u m) (pin : Pivot.PinneyCase m) (s : ℝ) :
    (atTime h pin s).x ^ 2 = Pivot.X m s :=
  div_pow _ _ 2

theorem local_rate (h : Ready u m) (pin : Pivot.PinneyCase m) (z : High)
    (s : ℝ) (n j : ℕ) :
    HasDerivAt (fun t => locF (atTime h pin t) z n j) (locD (atTime h pin s) z n j) s := by
  by_cases hn : n = 4
  · simp only [locF, locD, if_pos hn, time_square]
    exact deriv4 pin z s j
  · simp only [locF, locD, if_neg hn, time_square]
    exact trial_rate pin (small (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) z) s n j

variable (e : Normal m r) (a : Step.ThroughFour h pin r)
  (hr : ∀ (p : AtPoint) (z : High) (j : ℕ), j ≤ 4 → rad p z j = 0)
  (hl : ∀ (p : AtPoint) (z : High) (j : ℕ), j ≤ 4 → lon p z j = 0)
  (hv : ∀ (p : AtPoint) (z : High) (j : ℕ), j ≤ 3 → vol p z j = 0)
  (hc : ∀ (p : AtPoint) (z : High) (j : ℕ), j ≤ 3 →
    Step.curl 2 p (locF p z) (magnetic p z (locF p z) (locV p z)) j -
      (coeffs p z).rot 3 j = rhs p.c p.M p.t z (p.x^2) p.y j)

include hr hl hv hc

theorem point_test (p : AtPoint) (z : High) :
    Step.Test 2 p (coeffs p z) (locF p z) (locV p z)
      (magnetic p z (locF p z) (locV p z)) := by
  obtain ⟨ob,field⟩ := magnetic_ok p z (locF p z) (locV p z)
    rfl (outV p z) (outF p z) (fun _ => rfl)
  refine ⟨fun _ => rfl, rfl, rfl, rfl, fun n _ => outF p z n, fun n _ => outV p z n,
    ob, field, ?_, ?_, ?_, ?_⟩
  · exact fun j hj => sub_eq_zero.mp (hr p z j hj)
  · exact fun j hj => sub_eq_zero.mp (hl p z j hj)
  · exact fun j hj => sub_eq_zero.mp (hv p z j hj)
  · exact sub_eq_zero.mp (hc p z 1 (by decide))

def Identified (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) : Prop :=
  let z := high (normalized m r)
  let X : ℝ → Jets := fun s => locF (atTime h pin s) z
  let Y : ℝ → Jets := fun s => locV (atTime h pin s) z
  let Z : ℝ → Jets := fun s => magnetic (atTime h pin s) z (X s) (Y s)
  Step.Agrees 2 (Step.fourth h pin r) X Y Z ∧
  ∀ s j, j ≤ 3 → Step.residual h pin r s j =
    rhs (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) z (Pivot.X m s) (Pivot.Y m s) j

include e a

theorem identify_of_checks : Identified h pin r := by
  let z := high (normalized m r)
  let X : ℝ → Jets := fun s => locF (atTime h pin s) z
  let Y : ℝ → Jets := fun s => locV (atTime h pin s) z
  let Z : ℝ → Jets := fun s => magnetic (atTime h pin s) z (X s) (Y s)
  have same (s : ℝ) : Step.chart (normalized m r) 0 = coeffs (atTime h pin s) z :=
    chart_eq e a.1
  have b : Step.Trial 2 (atTime h pin) (Step.chart (normalized m r) 0) X Y Z := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [same s]
      exact point_test hr hl hv hc _ _
    · exact fun s n _ _ j => (local_rate h pin z s n j).differentiableAt
    · intro s n hn _ j
      simp only [X, Y, locV, flow3, if_neg (show n ≠ 0 by omega),
        (local_rate h pin z s n j).deriv]
  have low : ∀ s n, n ≤ 3 → ∀ j, X s n j = positions m r s n j := by
    intro s n hn j
    simp only [X, locF, if_neg (show n ≠ 4 by omega), time_square, positions, profile_eq a.1]
    rfl
  obtain ⟨ag,_⟩ := a.2.2.1 0 X Y Z b low
  refine ⟨ag,?_⟩
  intro s j hj
  have res := hc (atTime h pin s) z j hj
  rw [← same s, time_square] at res
  unfold Step.residual
  dsimp only
  rw [Step.curl_agrees ag]
  exact res

theorem eleven_of_checks :
    AllZero (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (high (normalized m r)) := by
  have ag := identify_of_checks e a hr hl hv hc
  apply (separate_all pin _).mp
  intro s j hj
  exact (ag.2 s j hj).symm.trans (a.2.1 s j hj)

theorem seven_of_checks :
    Seven (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (high (normalized m r)) := by
  obtain ⟨c,b⟩ := pin.signs
  exact seven_of_zero c (by linarith) (eleven_of_checks e a hr hl hv hc)

end QSR.Integration.Ord.Lead.Perm.Body.Four
