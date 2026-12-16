import QSR.Release2.mb.commuting_global
import Mathlib.Analysis.Asymptotics.Lemmas

/-! A quadratic variational estimate for flows, avoiding any assumption of
differentiability of the solution map in its initial point. -/
noncomputable section
set_option autoImplicit false
namespace QSR.CommutingFlows
open QSR.LocalJet QSR.Target Set Filter Metric
open scoped Topology ContDiff NNReal

theorem field_linear_remainder {X : Field} {K : ℝ≥0} (smooth : Differentiable ℝ X)
    (lip : LipschitzWith K (fderiv ℝ X)) (x w : V) :
    ‖X (x+w)-X x-fderiv ℝ X x w‖≤(K:ℝ)*‖w‖^2 := by
  let D := closedBall x ‖w‖
  have base : x∈D := mem_closedBall_self (norm_nonneg _)
  have endp : x+w∈D := by simp [D,mem_closedBall,dist_eq_norm]
  have bound (y : V) (hy : y∈D) : ‖fderiv ℝ X y - fderiv ℝ X x‖≤(K:ℝ)*‖w‖ :=
    (lip.norm_sub_le y x).trans (mul_le_mul_of_nonneg_left (show ‖y-x‖≤‖w‖ from hy) K.coe_nonneg)
  have h := (convex_closedBall x ‖w‖).norm_image_sub_le_of_norm_fderiv_le' (fun y _ => smooth y)
    bound base endp
  simpa [pow_two,mul_assoc] using h

theorem flow_displacement {Y : Field} (G : GlobalFlow Y) {M : ℝ} (cap : ∀ x,‖Y x‖≤M)
    (x : V) (h : ℝ) : ‖G.atTime h x-x‖≤M*|h| := by
  have b := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (G.velocity x t).hasDerivWithinAt) (fun t _ => cap _) (mem_univ 0) (mem_univ h)
  simpa [G.zero,Real.norm_eq_abs] using b

theorem flow_euler_remainder {Y : Field} (G : GlobalFlow Y) {L : ℝ≥0} {M : ℝ}
    (lip : LipschitzWith L Y) (cap : ∀ x,‖Y x‖≤M) (x : V) (h : ℝ) :
    ‖G.atTime h x-x-h • Y x‖ ≤ ((L:ℝ)*M)*h^2 := by
  let D := closedBall (0:ℝ) |h|
  let f := fun t : ℝ => G.atTime t x-t • Y x
  have d (t : ℝ) : HasDerivAt f (Y (G.atTime t x)-Y x) t := by
    exact (G.velocity x t).sub (by simpa using (hasDerivAt_id' t).smul_const (Y x))
  have mp : 0≤M := (norm_nonneg _).trans (cap x)
  have bound (t : ℝ) (ht : t∈D) : ‖Y (G.atTime t x)-Y x‖≤((L:ℝ)*M)*|h| := by
    have tt : |t|≤|h| := by simpa [D,mem_closedBall,Real.dist_eq] using ht
    exact (lip.norm_sub_le _ _).trans ((mul_le_mul_of_nonneg_left
      ((flow_displacement G cap x t).trans (mul_le_mul_of_nonneg_left tt mp)) L.coe_nonneg).trans_eq
      (mul_assoc _ _ _).symm)
  have b := (convex_closedBall (0:ℝ) |h|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (d t).hasDerivWithinAt) bound (mem_closedBall_self (abs_nonneg _))
    (show h∈D by simp [D,mem_closedBall,Real.dist_eq])
  change ‖f h-f 0‖≤_ at b
  simpa [f,G.zero,sub_right_comm,Real.norm_eq_abs,mul_assoc,←sq_abs,←sq] using b

/-- Uniform quadratic error for a transported Y-step. The bracket is only
needed along the reference X-trajectory up to the specified positive time. -/
theorem flow_transport_quadratic {X Y : Field} (F : GlobalFlow X) (G : GlobalFlow Y)
    (sx : ContDiff ℝ ∞ X) (sy : ContDiff ℝ ∞ Y) (cx : HasCompactSupport X) (cy : HasCompactSupport Y)
    {x : V} {t : ℝ} (tp : 0≤t)
    (bracket : ∀ r∈Icc 0 t, let y := F.atTime r x
      fderiv ℝ Y y (X y)=fderiv ℝ X y (Y y)) :
    ∃ C : ℝ, ∀ h : ℝ,
      ‖F.atTime t (G.atTime h x)-F.atTime t x-h • Y (F.atTime t x)‖≤C*h^2 := by
  obtain ⟨K,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cx sx (by simp)
  obtain ⟨D,ld⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (cx.fderiv ℝ) (sx.fderiv_right (m:=∞) (by simp)) (by simp)
  obtain ⟨L,ly⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cy sy (by simp)
  obtain ⟨M,cap⟩ := cy.exists_bound_of_continuous sy.continuous
  have mp : 0≤M := (norm_nonneg _).trans (cap x)
  let A := (L:ℝ)*M
  let J := (D:ℝ)*M^2
  refine ⟨gronwallBound A K J t,?_⟩
  intro h
  let path := fun r => F.atTime r x
  let P := fun r => path r + h • Y (path r)
  let Q := fun r => F.atTime r (G.atTime h x)
  let speed := fun r => X (path r)+h • fderiv ℝ Y (path r) (X (path r))
  have pd (r : ℝ) : HasDerivAt P (speed r) r :=
    (F.velocity x r).add (((sy.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (F.velocity x r)).const_smul h)
  have qd (r : ℝ) : HasDerivAt Q (X (Q r)) r := F.velocity _ _
  have resid (r : ℝ) (hr : r∈Ico 0 t) : dist (speed r) (X (P r))≤J*h^2 := by
    have e := field_linear_remainder (sx.differentiable (by simp)) ld (path r) (h • Y (path r))
    have scale := pow_le_pow_left₀ (norm_nonneg _) (cap (path r)) 2
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,map_smul] at e
    have shape : dist (speed r) (X (P r))=‖X (P r)-X (path r)-h • fderiv ℝ X (path r) (Y (path r))‖ := by
      rw [dist_comm,dist_eq_norm]
      dsimp only [speed]
      rw [bracket r (Ico_subset_Icc_self hr)]
      congr 1
      abel
    rw [shape]
    exact e.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left scale (sq_nonneg h)) D.coe_nonneg).trans_eq (by ring))
  have start : dist (Q 0) (P 0)≤A*h^2 := by
    simp only [Q,P,path,F.zero,dist_eq_norm,←sub_sub]
    exact flow_euler_remainder G ly cap x h
  have b := dist_le_of_approx_trajectories_ODE (v:=fun _ => X) (f:=Q) (g:=P)
    (fun _ => lip) (HasDerivAt.continuousOn fun r _ => qd r) (fun r _ => (qd r).hasDerivWithinAt)
    (fun r _ => (dist_self _).le) (HasDerivAt.continuousOn fun r _ => pd r)
    (fun r _ => (pd r).hasDerivWithinAt) resid start t (right_mem_Icc.mpr tp)
  simp only [dist_eq_norm,zero_add,sub_zero,Q,P,path,←sub_sub] at b
  apply b.trans_eq
  by_cases zero : (K:ℝ)=0
  · simp [gronwallBound,zero]; ring
  · simp [gronwallBound,zero]; ring

#print axioms flow_displacement
#print axioms field_linear_remainder
#print axioms flow_euler_remainder
#print axioms flow_transport_quadratic
end QSR.CommutingFlows
