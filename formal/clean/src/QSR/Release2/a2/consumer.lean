import QSR.Release2.a2.magnetic_time
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

noncomputable section
namespace QSR.MagneticTime
open QSR.LocalJet QSR.Target QSR.FluxTransport Matrix Set
open scoped ContDiff Topology

/-- The two nonzero quantities are physical magnetic derivative and geometric
curvature numerator at exactly the same time on the same orbit. -/
theorem physical_bend_and_change {Ω : Set V} {B : Field} {p : Scalar} {γ : ℝ → V}
    (equ : Equilibrium Ω B p) (inside : ∀ t, γ t ∈ closure Ω)
    (analytic : AnalyticOnNhd ℝ γ univ) (ode : ∀ t, HasDerivAt γ (B (γ t)) t)
    (variableSpeed : ∃ s t, strength B (γ s) ≠ strength B (γ t))
    (bend : ∃ t, deriv γ t ×₃ deriv (deriv γ) t ≠ 0) :
    ∃ t, deriv γ t ×₃ deriv (deriv γ) t ≠ 0 ∧ alongB B (γ t) ≠ 0 := by
  let A := fun t => deriv γ t ×₃ deriv (deriv γ) t
  have cA : Continuous A := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have c1 : ContDiffAt ℝ 0 (deriv γ) t := (analytic.deriv t (mem_univ t)).contDiffAt
    have c2 : ContDiffAt ℝ 0 (deriv (deriv γ)) t := (analytic.deriv.deriv t (mem_univ t)).contDiffAt
    exact ((crossCLM.contDiff.contDiffAt.comp t c1).clm_apply c2).continuousAt
  obtain ⟨t, ht⟩ := bend
  obtain ⟨q, hq, changed⟩ := simultaneous_curvature_and_alongB equ inside analytic ode variableSpeed
    cA.norm ⟨t, norm_ne_zero_iff.mpr ht⟩
  exact ⟨q, norm_ne_zero_iff.mp hq, changed⟩

/-- Every regular twice differentiable curve returning to a previous point bends somewhere. -/
theorem bend_of_return {γ : ℝ → V} {s t : ℝ} (γd : Differentiable ℝ γ)
    (vd : Differentiable ℝ (deriv γ)) (regular : ∀ q, deriv γ q ≠ 0)
    (st : s < t) (returns : γ s = γ t) : ∃ q, deriv γ q ×₃ deriv (deriv γ) q ≠ 0 := by
  classical
  by_contra! straight
  let v := deriv γ
  have coord : ∃ i, v s i ≠ 0 := by
    by_contra! zero
    exact regular s (funext zero)
  obtain ⟨i, hi⟩ := coord
  let ratio := fun q => (v q i)^2 / (v q ⬝ᵥ v q)
  have dr (q : ℝ) : HasDerivAt ratio 0 q := by
    obtain ⟨a, eq⟩ : ∃ a : ℝ, a • v q = deriv v q := by
      by_contra! h
      exact (crossProduct_ne_zero_iff_linearIndependent.mpr ((LinearIndependent.pair_iff' (regular q)).mpr h)) (straight q)
    have dq : HasDerivAt v (a • v q) q := eq ▸ (vd q).hasDerivAt
    have di := hasDerivAt_pi.mp dq i
    have dh := dotCLM.hasDerivAt_of_bilinear dq dq
    have nz : v q ⬝ᵥ v q ≠ 0 := dotProduct_self_eq_zero.not.mpr (regular q)
    have diff := ((di.pow 2).div dh nz)
    change HasDerivAt ratio _ q at diff
    convert diff using 1
    simp [dotProduct_smul, smul_dotProduct, smul_eq_mul, Pi.smul_apply, dotCLM]
    ring
  have roll := exists_hasDerivAt_eq_zero (f := fun q => γ q i) (f' := fun q => v q i) st
    ((continuous_apply i).comp γd.continuous).continuousOn (congrFun returns i)
    (fun q _ => hasDerivAt_pi.mp (γd q).hasDerivAt i)
  obtain ⟨q, _, zero⟩ := roll
  have eq := is_const_of_deriv_eq_zero (fun q => (dr q).differentiableAt) (fun q => (dr q).deriv) s q
  change (v s i)^2 / (v s ⬝ᵥ v s) = (v q i)^2 / (v q ⬝ᵥ v q) at eq
  change v q i = 0 at zero

  rw [zero, zero_pow (by decide : 2 ≠ 0), zero_div] at eq
  exact (div_ne_zero (pow_ne_zero _ hi) (dotProduct_self_eq_zero.not.mpr (regular s))) eq

/-- A returning magnetic trajectory needs only variable strength and real-analytic
position. Existence of a geometric bend follows from return and nonvanishing B. -/
theorem returning_orbit_bend_and_change {Ω : Set V} {B : Field} {p : Scalar} {γ : ℝ → V}
    (equ : Equilibrium Ω B p) (inside : ∀ t, γ t ∈ closure Ω)
    (analytic : AnalyticOnNhd ℝ γ univ) (ode : ∀ t, HasDerivAt γ (B (γ t)) t)
    (variableSpeed : ∃ s t, strength B (γ s) ≠ strength B (γ t))
    {s t : ℝ} (st : s < t) (returns : γ s = γ t) :
    ∃ q, deriv γ q ×₃ deriv (deriv γ) q ≠ 0 ∧ alongB B (γ q) ≠ 0 :=
  physical_bend_and_change equ inside analytic ode variableSpeed
    (bend_of_return (fun q => (ode q).differentiableAt)
      (fun q => (analytic.deriv q (mem_univ q)).differentiableAt)
      (fun q => (ode q).deriv ▸ equ.nonzero _ (inside q)) st returns)

#print axioms physical_bend_and_change
#print axioms bend_of_return
#print axioms returning_orbit_bend_and_change
end QSR.MagneticTime
