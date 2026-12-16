import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-! Smooth substitution on the space of continuous maps from a compact parameter
space, in its supremum norm. The target and source normed spaces may both be
infinite dimensional. -/
noncomputable section
namespace QSR.Nemytskii
open Set Metric Filter ContinuousMap
open scoped Topology ContDiff
universe u v
variable {K : Type v} [TopologicalSpace K] [CompactSpace K]

private def pointwiseLinear {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(K,E →L[ℝ] F) →ₗ[ℝ] C(K,E) →ₗ[ℝ] C(K,F) :=
  LinearMap.mk₂ ℝ (fun a h => (⟨fun p => a p (h p),a.continuous.clm_apply h.continuous⟩ : C(K,F)))
    (by intro a b h; ext p; simp)
    (by intro c a h; ext p; simp)
    (by intro a h j; ext p; simp)
    (by intro c a h; ext p; simp)

private def pointwise {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : C(K,E →L[ℝ] F) →L[ℝ] C(K,E) →L[ℝ] C(K,F) := by
  let A := pointwiseLinear (K:=K) (E:=E) (F:=F)
  have b (a : C(K,E →L[ℝ] F)) (h : C(K,E)) : ‖A a h‖ ≤ 1*‖a‖*‖h‖ := by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg h))).mpr
    intro p
    exact ((a p).le_opNorm (h p)).trans
      (mul_le_mul (a.norm_coe_le_norm p) (h.norm_coe_le_norm p) (norm_nonneg _) (norm_nonneg _))
  exact LinearMap.mkContinuous₂ (E:=C(K,E →L[ℝ] F)) (F:=C(K,E)) (G:=C(K,F)) (σ₁₃:=RingHom.id ℝ) (σ₂₃:=RingHom.id ℝ) A 1 b

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The exact Fréchet derivative is the pointwise derivative applied to the
perturbation. Uniformity follows from continuous postcomposition by `fderiv Y`:
a constant shift of the whole map realizes any nearby value at a chosen point. -/
private theorem substitution_derivative {Y : E → F} (sy : ContDiff ℝ ∞ Y) (u : C(K,E)) :
    HasFDerivAt (fun w : C(K,E) => (⟨Y,sy.continuous⟩ : C(E,F)).comp w)
      ((pointwise (K:=K) (E:=E) (F:=F)) ((⟨fderiv ℝ Y,sy.continuous_fderiv (by simp)⟩ : C(E,E →L[ℝ] F)).comp u)) u := by
  let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ Y,sy.continuous_fderiv (by simp)⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε positive
  have cont := (ContinuousMap.continuous_postcomp (X:=K) D).continuousAt (x:=u)
  obtain ⟨r,hr,close⟩ := (Metric.continuousAt_iff (f:=D.comp) (a:=u)).mp cont ε positive
  filter_upwards [ball_mem_nhds (0:C(K,E)) hr] with h hh
  have small : ‖h‖ < r := by simpa using hh
  apply (ContinuousMap.norm_le _ (mul_nonneg positive.le (norm_nonneg h))).mpr
  intro p
  have diff (z : E) (hz : z∈ball (u p) r) : ‖fderiv ℝ Y z - fderiv ℝ Y (u p)‖ ≤ ε := by
    let w := u + ContinuousMap.const K (z-u p)
    have gain : dist w u ≤ dist z (u p) := by
      apply (ContinuousMap.dist_le (f:=w) (g:=u) dist_nonneg).mpr
      intro t
      simp [w,dist_eq_norm]
    have hD := (ContinuousMap.dist_apply_le_dist (f:=D.comp w) (g:=D.comp u) p).trans_lt (close (gain.trans_lt hz))
    simpa [w,D,dist_eq_norm] using hD.le
  have hi : u p+h p ∈ ball (u p) r := by
    simpa [mem_ball,dist_eq_norm] using (h.norm_coe_le_norm p).trans_lt small
  have est := (convex_ball (u p) r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => sy.differentiable (by simp) z) diff (mem_ball_self hr) hi
  have bound := est.trans (mul_le_mul_of_nonneg_left (show ‖u p+h p-u p‖≤‖h‖ by simpa using h.norm_coe_le_norm p) positive.le)
  change ‖Y (u p+h p)-Y (u p)-fderiv ℝ Y (u p) (h p)‖≤ε*‖h‖
  simpa only [add_sub_cancel_left] using bound

/-- Evaluating the Fréchet derivative at a parameter is the ordinary
Fréchet derivative at the corresponding input value. -/
theorem fderiv_compact_substitution_apply {Y : E → F} (sy : ContDiff ℝ ∞ Y)
    (u h : C(K,E)) (p : K) :
    (fderiv ℝ (fun w : C(K,E) => (⟨Y,sy.continuous⟩ : C(E,F)).comp w) u h) p =
      fderiv ℝ Y (u p) (h p) := by
  rw [(substitution_derivative sy u).fderiv]
  rfl

/-- Substitution by a smooth real map is smooth for the supremum norm on
continuous maps from any compact topological parameter space. -/
theorem contDiff_compact_substitution {Y : E→F} (sy : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun u : C(K,E) => (⟨Y,sy.continuous⟩ : C(E,F)).comp u) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (ContinuousMap.continuous_postcomp ⟨Y,sy.continuous⟩)
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_fderiv]
    refine ⟨fun u => (substitution_derivative sy u).differentiableAt,by simp,?_⟩
    have eqn : fderiv ℝ (fun u : C(K,E) => (⟨Y,sy.continuous⟩ : C(E,F)).comp u)=fun u =>
        (pointwise (K:=K) (E:=E) (F:=F)) ((⟨fderiv ℝ Y,sy.continuous_fderiv (by simp)⟩ : C(E,E →L[ℝ] F)).comp u) :=
      funext fun u => (substitution_derivative sy u).fderiv
    rw [eqn]
    have nested := ih (F:=E →L[ℝ] F) (Y:=fderiv ℝ Y) (contDiff_infty_iff_fderiv.mp sy).2
    exact nested.continuousLinearMap_comp (pointwise (K:=K) (E:=E) (F:=F))

end QSR.Nemytskii
