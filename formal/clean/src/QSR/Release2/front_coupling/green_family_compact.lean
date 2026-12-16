import QSR.Release2.front_coupling.green_family_jets
import QSR.Release2.front_coupling.projected_family_mean

/-! Selecting all kernel and coefficient bounds on a single compact product.
The joint label l is allowed to enter all background rows and both Green
parameters. -/
noncomputable section
namespace QSR.ProjectedTransport
open QSR.FrontGreen Set MeasureTheory Function
open scoped Topology ContDiff
open private smooth_integral from QSR.Release2.circle_front_linear.circle_inverse
open private radial_der angle_der from QSR.Release2.circle_front_linear.circle_energy
set_option maxHeartbeats 900000

abbrev Joint (f : ℝ→Cyl) := ContDiff ℝ ∞ (Function.uncurry f)

theorem Joint.dr {f : ℝ→Cyl} (hf : Joint f) : Joint (fun l => FrontGreen.dr (f l)) := by
  let w : ℝ×(ℝ×ℝ) := (0,1,0)
  have hd : (fun q : ℝ×(ℝ×ℝ) => fderiv ℝ (uncurry f) q w) = uncurry (fun l => FrontGreen.dr (f l)) := by
    funext q
    have h := (hf.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2.1
      ((hasDerivAt_const q.2.1 q.1).prodMk ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2)))
    exact h.deriv.symm
  rw [Joint,←hd]
  exact (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem Joint.angle {T : ℝ} {f : ℝ→Loop T} (hf : Joint (fun l => (f l).val)) :
    Joint (fun l => (f l).dt.val) := by
  let w : ℝ×(ℝ×ℝ) := (0,0,1)
  let F := uncurry (fun l => (f l).val)
  have hd : (fun q : ℝ×(ℝ×ℝ) => fderiv ℝ F q w) = uncurry (fun l => (f l).dt.val) := by
    funext q
    have h := (hf.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2.2
      ((hasDerivAt_const q.2.2 q.1).prodMk ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2)))
    exact h.unique (angle_der (f q.1).smooth q.2.1 q.2.2)
  rw [Joint,←hd]
  exact (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem joint_scalar_deriv {f : ℝ→ℝ→ℝ} (hf : ContDiff ℝ ∞ (uncurry f)) :
    ContDiff ℝ ∞ (uncurry fun l => deriv (f l)) := by
  have h : (fun q : ℝ×ℝ => fderiv ℝ (uncurry f) q (0,1))=uncurry (fun l => deriv (f l)) := by
    funext q
    exact ((hf.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv.symm
  rw [←h]
  exact (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem Joint.loop_dr {T : ℝ} {f : ℝ→Loop T} (hf : Joint (fun l => (f l).val)) :
    Joint (fun l => (f l).dr.val) := by
  have eqn : (fun l => (f l).dr.val)=fun l => FrontGreen.dr (f l).val := by
    funext l p
    exact (radial_der (f l).smooth p.1 p.2).deriv.symm
  rw [eqn]
  exact Joint.dr hf

theorem Joint.mean {T : ℝ} {f : ℝ→Loop T} (hf : Joint (fun l => (f l).val)) :
    ContDiff ℝ ∞ (uncurry fun l => (f l).mean) := by
  have h : ContDiff ℝ ∞ (fun q : (ℝ×ℝ)×ℝ => f q.1.1 (q.1.2,q.2)) :=
    hf.comp (f:=fun q : (ℝ×ℝ)×ℝ => (q.1.1,q.1.2,q.2)) (by fun_prop)
  exact (smooth_integral h T).div_const T

theorem joint_kernel {T : ℝ} (hp : 0<T) {a b : ℝ→ℝ→ℝ}
    (sa : ContDiff ℝ ∞ (uncurry a)) (sb : ContDiff ℝ ∞ (uncurry b)) (an : ∀ l r, a l r≠0) :
    Joint (fun l => kernel T (a l) (b l)) := by
  let l := fun p : ℝ×(ℝ×ℝ) => (p.1,p.2.1)
  have sl : ContDiff ℝ ∞ l := by dsimp [l]; fun_prop
  have A := sa.comp sl
  have B := sb.comp sl
  have wt := CircleInverse.weight_smooth.comp (B.prodMk (contDiff_snd.comp contDiff_snd))
  have wT := CircleInverse.weight_smooth.comp (B.prodMk (contDiff_const (c:=T)))
  exact wt.div (A.mul wT) (fun q => mul_ne_zero (an _ _) (CircleInverse.weight_positive _ hp).ne')

theorem joint_supJets {J : Type*} {T L R : ℝ} {S : Set ℝ} (hs : IsCompact S)
    {k : ℝ→Cyl} (hk : Joint k) (label : J→ℝ) (mem : ∀ j, label j∈S) (n : ℕ) :
    SupJets T L R n (fun j => k (label j)) := by
  induction n generalizing k with
  | zero => exact compact_sup hs hk.continuous.continuousOn label mem
  | succ n ih => exact ⟨ih hk,ih (Joint.dr hk)⟩

/-- Compact simultaneous choice for the fixed geometric observable and its
radial derivative, including the reciprocal of its circle mean. -/
theorem joint_mean_inputs {J : Type*} {T L R : ℝ} {S : Set ℝ} (hs : IsCompact S)
    {A H : ℝ→Loop T} (sa : Joint (fun l => (A l).val)) (sh : Joint (fun l => (H l).val))
    (nz : ∀ l∈S, ∀ r∈Icc L R, (A l).mean r≠0) (label : J→ℝ) (mem : ∀ j, label j∈S) :
    MeanUniformity (fun j => A (label j)) (fun j => H (label j)) L R :=
  ⟨compact_sup hs sa.continuous.continuousOn label mem,
    compact_sup hs (Joint.loop_dr sa).continuous.continuousOn label mem,
    compact_sup hs sh.continuous.continuousOn label mem,
    compact_sup hs (Joint.loop_dr sh).continuous.continuousOn label mem,
    compact_scalar_sup (L:=L) (R:=R) (k:=fun l r => -((A l).mean r)⁻¹) hs ((Joint.mean sa).continuous.continuousOn (s:=S ×ˢ Icc L R) |>.inv₀
      (fun z hz => nz z.1 hz.1 z.2 hz.2) |>.neg) label mem,
    compact_scalar_sup hs (Joint.mean (Joint.loop_dr sa)).continuous.continuousOn label mem⟩

end QSR.ProjectedTransport
