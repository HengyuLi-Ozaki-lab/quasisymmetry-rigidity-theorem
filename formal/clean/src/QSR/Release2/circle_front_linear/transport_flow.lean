import QSR.TokamakFlowInvariants
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace QSR.MagneticFlow
open QSR.LocalJet Set Filter
open scoped ContDiff Topology
open private linear_unique from QSR.TokamakFlowInvariants

/-- The actual autonomous Euclidean flow, expressed as a joint position map.
Periods are needed only when passing to Fourier coefficients. -/
structure SmoothFlow (Y : V → V) (η : ℝ × V → V) : Prop where
  smooth : ContDiff ℝ ∞ η
  initial (x : V) : η (0,x)=x
  ode (x : V) (t : ℝ) : HasDerivAt (fun s => η (s,x)) (Y (η (t,x))) t

variable {η : ℝ × V → V} {Y J : V → V}

private theorem column {t : ℝ} {x : V} (h : SmoothFlow Y η) (w : V) :
    fderiv ℝ (fun j => η (t,j)) x w = fderiv ℝ η (t,x) (0,w) := by
  have j := (h.smooth.differentiable (by simp) (t,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  exact DFunLike.congr_fun j.fderiv w

private theorem variational (h : SmoothFlow Y η) (sy : ContDiff ℝ ∞ Y) (x w : V) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ η (s,x) (0,w))
      (fderiv ℝ Y (η (t,x)) (fderiv ℝ η (t,x) (0,w))) t := by
  let z := (t,x)
  let e : ℝ × V := (1,0)
  let d : ℝ × V := (0,w)
  have df := h.smooth.differentiable (by simp) z
  have dd := (h.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have ev (v : ℝ × V) := (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp z dd.hasFDerivAt
  have velocity : (fun q => fderiv ℝ η q e)=Y ∘ η := by
    funext q
    exact ((h.smooth.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).unique (h.ode q.2 q.1)
  have velD : fderiv ℝ (fderiv ℝ η) z d e = fderiv ℝ Y (η z) (fderiv ℝ η z d) := by
    have eqn := (ev e).fderiv
    change fderiv ℝ (fun q => fderiv ℝ η q e) z = _ at eqn
    rw [velocity, fderiv_comp z (sy.differentiable (by simp) _) df] at eqn
    exact (DFunLike.congr_fun eqn d).symm
  have mixed : fderiv ℝ (fderiv ℝ η) z e d=fderiv ℝ Y (η z) (fderiv ℝ η z d) :=
    ((h.smooth.contDiffAt.of_le (m := 2) (by norm_cast)).isSymmSndFDerivAt (by simp) e d).trans velD
  exact ((ev d).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).congr_deriv mixed

/-- Commuting vector fields are pushed forward by the real flow of Y. -/
theorem push_of_commuting (h : SmoothFlow Y η) (sy : ContDiff ℝ ∞ Y) (sj : Differentiable ℝ J)
    (comm : ∀ y, fderiv ℝ J y (Y y)=fderiv ℝ Y y (J y)) (x : V) (t : ℝ) :
    fderiv ℝ (fun y => η (t,y)) x (J x)=J (η (t,x)) := by
  rw [column h]
  apply linear_unique (J := univ) convex_univ (mem_univ _) (mem_univ _)
    (A := fun s => fderiv ℝ Y (η (s,x))) (t := t)
    (f := fun j => fderiv ℝ η (j,x) (0,J x)) (g := fun j => J (η (j,x)))
  · exact ((sy.fderiv_right (m := ∞) (by simp)).continuous.comp (h.smooth.continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn
  · exact fun s _ => variational h sy x (J x) s
  · intro s _
    rw [← comm]
    exact (sj _).hasFDerivAt.comp_hasDerivAt s (h.ode x s)
  · rw [← column h, h.initial, show (fun y => η (0,y))=id from funext h.initial, fderiv_id]
    rfl

theorem frozen_scalar {f : V → ℝ} (h : SmoothFlow Y η) (sf : Differentiable ℝ f)
    (advected : ∀ x, fderiv ℝ f x (Y x)=0) (x : V) (t : ℝ) : f (η (t,x))=f x := by
  have d (s : ℝ) : HasDerivAt (fun j => f (η (j,x))) 0 s := by
    rw [← advected (η (s,x))]
    exact (sf _).hasFDerivAt.comp_hasDerivAt s (h.ode x s)
  simpa only [h.initial] using is_const_of_deriv_eq_zero
    (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0

/-- The derivative of a pulled-back scalar is a spatial derivative along
the original divergence-free generator. This avoids transporting the measure. -/
theorem derivative_of_pullback (h : SmoothFlow Y η) (sy : ContDiff ℝ ∞ Y) {f : V → ℝ}
    (sf : Differentiable ℝ f) (t : ℝ) (x : V) :
    HasDerivAt (fun s => f (η (s,x))) (fderiv ℝ (fun y => f (η (t,y))) x (Y x)) t := by
  have eqn := push_of_commuting h sy (sy.differentiable (by simp)) (fun _ => rfl) x t
  have d := (h.smooth.differentiable (by simp) (t,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have dy : DifferentiableAt ℝ (fun y => η (t,y)) x := d.differentiableAt
  change HasDerivAt _ (fderiv ℝ (f ∘ (fun y => η (t,y))) x (Y x)) t
  rw [fderiv_comp x (sf (η (t,x))) dy,ContinuousLinearMap.comp_apply,eqn]
  exact (sf _).hasFDerivAt.comp_hasDerivAt t (h.ode x t)

#print axioms push_of_commuting
#print axioms frozen_scalar
#print axioms derivative_of_pullback
end QSR.MagneticFlow
