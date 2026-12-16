import AnalyticRing

/-! Arclength differentiation on complex-valued real analytic functions. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet

def D : Derivation ℂ R R where
  toFun a := ⟨deriv a.val, fun s => (analytic a s).deriv⟩
  map_add' a b := by
    apply Subtype.ext
    funext s
    exact ((analytic a s).differentiableAt.hasDerivAt.add
      (analytic b s).differentiableAt.hasDerivAt).deriv
  map_smul' r a := by
    apply Subtype.ext
    funext s
    exact ((analytic a s).differentiableAt.hasDerivAt.const_smul r).deriv
  map_one_eq_zero' := by
    apply Subtype.ext
    funext s
    exact (hasDerivAt_const s (1:ℂ)).deriv
  leibniz' a b := by
    apply Subtype.ext
    funext s
    change deriv (fun x => a.val x * b.val x) s = a.val s * deriv b.val s + b.val s * deriv a.val s
    rw [((analytic a s).differentiableAt.hasDerivAt.mul
      (analytic b s).differentiableAt.hasDerivAt).deriv]
    ring

theorem deriv_at (a : R) (s : ℝ) : (D a).val s = deriv a.val s := rfl

theorem deriv_lift {f : ℝ → ℝ} (hf : ∀ s, AnalyticAt ℝ f s) :
    D (lift f hf) = lift (deriv f) (fun s => (hf s).deriv) := by
  apply Subtype.ext
  funext s
  exact (hf s).differentiableAt.hasDerivAt.ofReal_comp.deriv

theorem iter_lift (n : ℕ) {f : ℝ → ℝ} (hf : ∀ s, AnalyticAt ℝ f s) :
    (D^[n] (lift f hf)).val = fun s => ((deriv^[n] f s : ℝ) : ℂ) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,deriv_lift]
    exact ih (fun s => (hf s).deriv)

end QSR.Integration.Ord.AxisField
