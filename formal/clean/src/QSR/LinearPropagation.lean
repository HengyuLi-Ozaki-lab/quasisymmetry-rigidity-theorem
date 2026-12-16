import QSR.Local
import Mathlib.Analysis.ODE.Gronwall

namespace QSR.LinearPropagation

open Set QSR.LocalJet

/-- A homogeneous linear ODE with continuous coefficients preserves zero
in both time directions. The Lipschitz bound is taken on a compact interval
containing the two times, so no global bound is required. -/
theorem zero_of_linear_ode (A : ℝ → V →L[ℝ] V) (f : ℝ → V) (hA : Continuous A)
    (hf : ∀ s, HasDerivAt f (A s (f s)) s) {s t : ℝ} (hs : f s = 0) : f t = 0 := by
  let a := min s t - 1
  let b := max s t + 1
  have hsI : s ∈ Ioo a b := ⟨by dsimp [a]; linarith [min_le_left s t],
    by dsimp [b]; linarith [le_max_left s t]⟩
  have htI : t ∈ Ioo a b := ⟨by dsimp [a]; linarith [min_le_right s t],
    by dsimp [b]; linarith [le_max_right s t]⟩
  obtain ⟨u, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a b).Nonempty from ⟨s, Ioo_subset_Icc_self hsI⟩) (hA.nnnorm.continuousOn)
  apply ODE_solution_unique_of_mem_Ioo (v := fun y z => A y z) (s := fun _ => Set.univ)
    (K := ‖A u‖₊) (g := fun _ => 0) _ hsI _ _ hs htI
  · intro v hv
    exact ((A v).lipschitz.weaken (hmax (Ioo_subset_Icc_self hv))).lipschitzOnWith
  · exact fun t _ => ⟨hf t, mem_univ _⟩
  · exact fun t _ => ⟨by simpa using hasDerivAt_const t (0 : V), mem_univ _⟩

#print axioms zero_of_linear_ode

end QSR.LinearPropagation
