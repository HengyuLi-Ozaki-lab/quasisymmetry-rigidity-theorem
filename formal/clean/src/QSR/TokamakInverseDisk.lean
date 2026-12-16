import QSR.CircleElimination
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smoothness on a common open disk for the actual chosen inverse of the
physical normal coordinates. -/
noncomputable section
namespace QSR.Target
open QSR.CircleElimination Filter Function Set
open scoped ContDiff Topology

/-- Smoothness of P on one neighbourhood, a C¹ germ of S, and their genuine
two-sided inverse germs give C∞ regularity of this same S on a single disk. -/
theorem tokamak_normal_inverse_smooth_disk {P S : Plane → Plane} (s₀ : S 0 = 0)
    (smoothP : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ P w) (smoothS : ContDiffAt ℝ 1 S 0)
    (left : S ∘ P =ᶠ[𝓝 (0:Plane)] id) (right : P ∘ S =ᶠ[𝓝 (0:Plane)] id) :
    ∃ r > 0, ∀ p ∈ Metric.ball (0:Plane) r, ContDiffAt ℝ ∞ S p := by
  have ts : Tendsto S (𝓝 0) (𝓝 0) := (congrArg (fun w => Tendsto S (𝓝 0) (𝓝 w)) s₀).mp smoothS.continuousAt
  have near : ∀ᶠ p in 𝓝 (0:Plane), ContDiffAt ℝ ∞ S p := by
    filter_upwards [ts.eventually smoothP,smoothS.eventually (by simp),
      ts.eventually left.eventuallyEq_nhds,right.eventuallyEq_nhds,right] with p sp ss l r h
    change P (S p) = p at h
    have ds := ss.differentiableAt le_rfl
    have dp := sp.differentiableAt (by simp)
    have si : HasFDerivAt S (fderiv ℝ S p) (P (S p)) := by rw [h]; exact ds.hasFDerivAt
    have dl := ((si.comp (S p) dp.hasFDerivAt).congr_of_eventuallyEq l.symm).unique (hasFDerivAt_id _)
    have dr := ((dp.hasFDerivAt.comp p ds.hasFDerivAt).congr_of_eventuallyEq r.symm).unique (hasFDerivAt_id _)
    let e := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ P (S p)) (fderiv ℝ S p) (DFunLike.congr_fun dl) (DFunLike.congr_fun dr)
    have de : HasFDerivAt P e.toContinuousLinearMap (S p) := dp.hasFDerivAt
    have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
    have same := (sp.hasStrictFDerivAt' de hn).localInverse_unique (g := S) l
    exact h ▸ (sp.to_localInverse de hn).congr_of_eventuallyEq same
  obtain ⟨r,rp,small⟩ := Metric.mem_nhds_iff.mp near
  exact ⟨r,rp,fun _ hp => small hp⟩

#print axioms tokamak_normal_inverse_smooth_disk
end QSR.Target
