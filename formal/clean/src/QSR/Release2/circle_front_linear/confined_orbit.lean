import QSR.Release2.circle_front_linear.magnetic_axis_time
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Bending of complete magnetic trajectories in the bounded physical vessel. -/
noncomputable section
namespace QSR.InteriorMagneticTime
open QSR.Target QSR.LocalJet QSR.FluxTransport Set Matrix Filter
open scoped ContDiff Topology

private theorem positive_square {v : V} (h : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr h))

private theorem small_deriv_of_bounded {f d : ℝ → ℝ} (df : ∀ t, HasDerivAt f (d t) t)
    {M : ℝ} (bounded : ∀ t, |f t|≤M) {ε : ℝ} (pos : 0<ε) : ∃ t, |d t|<ε := by
  have hn := (abs_nonneg _).trans (bounded 0)
  let T := (2*M+1)/ε
  have tp : 0<T := div_pos (by linarith) pos
  obtain ⟨t,_,eqn⟩ := exists_hasDerivAt_eq_slope f d tp
    (continuous_iff_continuousAt.mpr fun t => (df t).continuousAt).continuousOn (fun t _ => df t)
  refine ⟨t,?_⟩
  rw [sub_zero] at eqn
  rw [eqn,abs_div,abs_of_pos tp,div_lt_iff₀ tp]
  have cap := (abs_sub (f T) (f 0)).trans (add_le_add (bounded T) (bounded 0))
  have prod : ε*T=2*M+1 := by dsimp [T]; field_simp
  linarith

/-- A globally confined regular magnetic orbit must bend, even if it never returns to its starting point. -/
theorem confined_orbit_bends {Ω : Set V} {B : Field} {p : Scalar} (dom : Domain Ω)
    (equ : Equilibrium Ω B p) {γ : ℝ → V} (inside : ∀ t, γ t ∈ closure Ω)
    (ode : ∀ t, HasDerivAt γ (B (γ t)) t) (vd : Differentiable ℝ (deriv γ)) :
    ∃ q, deriv γ q ×₃ deriv (deriv γ) q ≠ 0 := by
  classical
  let v := deriv γ
  have vel (t) : v t=B (γ t) := (ode t).deriv
  have nz (t) : v t≠0 := vel t ▸ equ.nonzero _ (inside t)
  by_contra! straight
  obtain ⟨i,hi⟩ : ∃ i, v 0 i≠0 := by
    by_contra! allzero
    exact nz 0 (funext allzero)
  let ratio := fun t => (v t i)^2/(v t ⬝ᵥ v t)
  have dr (t) : HasDerivAt ratio 0 t := by
    obtain ⟨a,eq⟩ : ∃ a : ℝ, a • v t=deriv v t := by
      by_contra! h
      exact (crossProduct_ne_zero_iff_linearIndependent.mpr ((LinearIndependent.pair_iff' (nz t)).mpr h)) (straight t)
    have dv : HasDerivAt v (a • v t) t := eq ▸ (vd t).hasDerivAt
    have diff := (((hasDerivAt_pi.mp dv i).pow 2).div (dotCLM.hasDerivAt_of_bilinear dv dv) (positive_square (nz t)).ne')
    change HasDerivAt ratio _ t at diff
    convert diff using 1
    simp [dotProduct_smul,smul_dotProduct,smul_eq_mul,Pi.smul_apply,dotCLM]
    ring
  have const := is_const_of_deriv_eq_zero (fun t => (dr t).differentiableAt) (fun t => (dr t).deriv)
  have rp : 0<ratio 0 := div_pos (sq_pos_of_ne_zero hi) (positive_square (nz 0))
  have cs : ContinuousOn (strength B) (closure Ω) := by
    intro x hx
    have h := smoothAt_of_near equ.smoothB hx
    exact (((dotCLM.contDiff.contDiffAt.comp x h).clm_apply h).continuousAt).continuousWithinAt
  obtain ⟨x,hx,minimum⟩ := dom.bounded.isCompact_closure.exists_isMinOn ⟨γ 0,inside 0⟩ cs
  let δ := Real.sqrt (ratio 0 * strength B x)
  have prodpos := mul_pos rp (positive_square (equ.nonzero x hx))
  have dp : 0<δ := Real.sqrt_pos.mpr prodpos
  obtain ⟨M,bounded⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (f:=fun y : V => y i) (continuous_apply i).continuousOn
  obtain ⟨t,small⟩ := small_deriv_of_bounded (f:=fun s => γ s i) (d:=fun s => v s i)
    (fun s => by simpa only [vel s] using (hasDerivAt_pi.mp (ode s) i)) (fun s => bounded _ (inside s)) dp
  have same := const t 0
  change (v t i)^2/(v t ⬝ᵥ v t)=ratio 0 at same
  have eqn := (div_eq_iff (positive_square (nz t)).ne').mp same
  have lower : strength B x≤v t ⬝ᵥ v t := by rw [vel]; exact minimum (inside t)
  have square : δ^2=ratio 0*strength B x := Real.sq_sqrt prodpos.le
  have little := mul_self_lt_mul_self (abs_nonneg _) small
  nlinarith [mul_le_mul_of_nonneg_left lower rp.le,sq_abs (v t i)]

/-- Consumer on an entire nonwall magnetic orbit, without a return condition. -/
theorem confined_orbit_of_flow_existence (flows : PeriodicSmoothFlowExists)
    {Ω : Set V} {B : Field} {p ψ : Scalar} (dom : Domain Ω) (equ : Equilibrium Ω B p)
    (flux : Flux Ω B p ψ) {γ : ℝ → V} {c : ℝ} (inside : ∀ t, γ t ∈ closure Ω)
    (level : ∀ t, ψ (γ t)=c) (nonwall : ∀ x∈frontier Ω, ψ x≠c)
    (ode : ∀ t, HasDerivAt γ (B (γ t)) t) (variableSpeed : ∃ s t, strength B (γ s)≠strength B (γ t)) :
    ∃ q, deriv γ q ×₃ deriv (deriv γ) q≠0 ∧ alongB B (γ q)≠0 := by
  have analytic : AnalyticOnNhd ℝ γ univ := fun q _ => interior_orbit_of_flow_existence flows dom equ flux
    (inside q) (level q ▸ nonwall) (Eventually.of_forall ode)
  exact QSR.MagneticTime.physical_bend_and_change equ inside analytic ode variableSpeed
    (confined_orbit_bends dom equ inside ode fun q => (analytic.deriv q (mem_univ q)).differentiableAt)

#print axioms confined_orbit_bends
#print axioms confined_orbit_of_flow_existence
end QSR.InteriorMagneticTime
