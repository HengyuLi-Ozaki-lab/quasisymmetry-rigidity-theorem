import FourPosition
import FourInputs
import FourRows

/-! The candidate keeps the original degree-three table verbatim. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Four
open QSR.Projection.Gauged

def locF (p : AtPoint) (z : High) : Jets := fun n j =>
  if n = 4 then pos4 p.c p.M p.t z (p.x^2) p.y j
  else trialF p.c p.M p.t (small p.c p.M p.t z) (p.x^2) p.y n j

def locD (p : AtPoint) (z : High) : Jets := fun n j =>
  if n = 4 then rate4 p.c p.M p.t z (p.x^2) p.y j
  else trialD p.c p.M p.t (small p.c p.M p.t z) (p.x^2) p.y n j

def locV (p : AtPoint) (z : High) : Jets := flow3 p (locF p z) (locD p z)

def coeffs (p : AtPoint) (z : High) := Step.chart (prescribed p.c p.M p.t z) 0

def rad (p : AtPoint) (z : High) (j : ℕ) :=
  conv p.metric (Step.num p (coeffs p z) (locF p z) (locV p z)) (radial (locF p z)) 4 j -
    (coeffs p z).rad 4 j

def lon (p : AtPoint) (z : High) (j : ℕ) :=
  conv p.metric (Step.num p (coeffs p z) (locF p z) (locV p z)) (locV p z) 4 j -
    (coeffs p z).pair 4 j

def vol (p : AtPoint) (z : High) (j : ℕ) :=
  conv dot (locV p z) (conv cross (dX (locF p z)) (dY (locF p z))) 3 j -
    (coeffs p z).vol 3 j

theorem outF (p : AtPoint) (z : High) (n j : ℕ) (g : n < j) : locF p z n j = 0 := by
  unfold locF
  split
  · obtain ⟨i,rfl⟩ : ∃ i, j = i+5 := ⟨j-5,by omega⟩
    rfl
  · exact trial_outF _ _ _ _ _ _ _ _ g

theorem outD (p : AtPoint) (z : High) (n j : ℕ) (g : n < j) : locD p z n j = 0 := by
  unfold locD
  split
  · obtain ⟨i,rfl⟩ : ∃ i, j = i+5 := ⟨j-5,by omega⟩
    rfl
  · exact trial_outD _ _ _ _ _ _ _ _ g

theorem outV (p : AtPoint) (z : High) (n j : ℕ) (g : n < j) : locV p z n j = 0 := by
  by_cases h : n = 0
  · simp [locV,flow3,h,show j ≠ 0 by omega]
  · simp [locV,flow3,h,outF p z n j g,outD p z n j g,AtPoint.conn]

end QSR.Integration.Ord.Lead.Perm.Body.Four
