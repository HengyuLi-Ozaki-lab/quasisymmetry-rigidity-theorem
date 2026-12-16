import QSR.TokamakClock
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smooth half-line derivative data for the descent of an odd function. -/

noncomputable section
namespace QSR.Whitney
open QSR.Target Set Real MeasureTheory
open scoped ContDiff Topology Interval

/-- Division of f(x)-f(0) by x through the origin. -/
private def divided (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv f (x*t)

private theorem smooth_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  simpa only [← fderiv_deriv] using
    (hf.contDiffAt (x := x)).fderiv_right (m := ∞) (by simp) |>.clm_apply
      (contDiffAt_const (c := (1 : ℝ)))

private theorem smooth_divided {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (divided f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact tokamak_fixed_interval_integral_smooth (D := (univ : Set ℝ))
    (F := fun q : ℝ × ℝ => deriv f (q.1*q.2)) isOpen_univ
    (fun x _ t _ => (smooth_deriv hf).contDiffAt.comp (x,t) (contDiffAt_fst.mul contDiffAt_snd))
    (mem_univ x)

private theorem division_identity {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    x * divided f x = f x - f 0 := by
  have d (s : ℝ) (_ : s ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => f (x*t)) (x*deriv f (x*s)) s := by
    have comp := ((hf.differentiable (by simp) (x*s)).hasDerivAt).comp s
      ((hasDerivAt_id s).const_mul x)
    simpa [Function.comp_def, mul_comm] using comp
  have c : Continuous (fun t : ℝ => x * deriv f (x*t)) :=
    continuous_const.mul ((smooth_deriv hf).continuous.comp (continuous_const.mul continuous_id))
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable 0 1)
  simpa only [divided, intervalIntegral.integral_const_mul, mul_one, mul_zero] using integral

private theorem divided_even {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (odd : ∀ t, f (-t) = -f t) (x : ℝ) : divided f (-x) = divided f x := by
  by_cases zero : x=0
  · simp [zero]
  have f0 : f 0 = 0 := by have h := odd 0; simp only [neg_zero] at h; linarith
  have left := division_identity hf (-x)
  have right := division_identity hf x
  rw [odd x, f0, sub_zero, neg_mul] at left
  rw [f0, sub_zero] at right
  exact mul_left_cancel₀ zero (by linarith)

private theorem derivative_odd {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (even : ∀ x, f (-x) = f x) (x : ℝ) : deriv f (-x) = -deriv f x := by
  have d := ((hf.differentiable (by simp) (-x)).hasDerivAt).comp x (hasDerivAt_neg x)
  have eq : (fun t : ℝ => f (-t)) = f := funext even
  have negd : HasDerivAt f (-deriv f (-x)) x := by
    simpa [Function.comp_def, eq] using d
  linarith [negd.deriv]

/-- The recurrence differentiates an even function with respect to x². -/
private def radialChain (m : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => divided m
  | n+1 => fun t => divided (deriv (radialChain m n)) t / 2

private theorem chain_regular (m : ℝ → ℝ) (hm : ContDiff ℝ ∞ m)
    (odd : ∀ x, m (-x) = -m x) (n : ℕ) :
    ContDiff ℝ ∞ (radialChain m n) ∧ ∀ x, radialChain m n (-x) = radialChain m n x := by
  induction n with
  | zero => exact ⟨smooth_divided hm, divided_even hm odd⟩
  | succ n ih =>
    have sm := smooth_deriv ih.1
    exact ⟨(smooth_divided sm).div_const 2, fun x => by
      change divided (deriv (radialChain m n)) (-x) / 2 = _
      rw [divided_even sm (derivative_odd ih.1 ih.2)]
      rfl⟩

/-- Smooth data on the closed half-line, retaining all derivatives at zero as
continuous limits. The global smooth odd input factorises through the square. -/
theorem odd_half_chain (m : ℝ → ℝ) (hm : ContDiff ℝ ∞ m) (odd : ∀ x, m (-x) = -m x) :
    ∃ D : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (D n) (Set.Ici 0)) ∧
      (∀ n x, 0 < x → HasDerivAt (D n) (D (n+1) x) x) ∧
      (∀ t, m t = t * D 0 (t^2)) := by
  let D := fun (n : ℕ) (x : ℝ) => radialChain m n (Real.sqrt x)
  refine ⟨D,fun n => ((chain_regular m hm odd n).1.continuous.comp Real.continuous_sqrt).continuousOn, ?_, ?_⟩
  · intro n x hx
    obtain ⟨sn, en⟩ := chain_regular m hm odd n
    have o := derivative_odd sn en
    have z : deriv (radialChain m n) 0 = 0 := by
      have zz := o 0
      simp only [neg_zero] at zz
      linarith
    have d := ((sn.differentiable (by simp) (Real.sqrt x)).hasDerivAt).comp x
      (Real.hasDerivAt_sqrt hx.ne')
    have idn := division_identity (smooth_deriv sn) (Real.sqrt x)
    rw [z, sub_zero] at idn
    convert d using 1
    change divided (deriv (radialChain m n)) (Real.sqrt x) / 2 =
      deriv (radialChain m n) (Real.sqrt x) * (1 / (2 * Real.sqrt x))
    rw [← idn]
    field_simp [(Real.sqrt_pos.2 hx).ne']
    ring
  · intro t
    have z : m 0 = 0 := by have h := odd 0; simp only [neg_zero] at h; linarith
    have eqn := division_identity hm t
    rw [z, sub_zero] at eqn
    change m t = t * divided m (Real.sqrt (t^2))
    rw [Real.sqrt_sq_eq_abs]
    rcases le_total 0 t with p|p
    · rwa [abs_of_nonneg p, eq_comm]
    · rw [abs_of_nonpos p, divided_even hm odd, eq_comm]
      exact eqn

#print axioms odd_half_chain
end QSR.Whitney
