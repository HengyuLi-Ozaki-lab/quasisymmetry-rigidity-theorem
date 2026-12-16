import QSR.Release2.circle_front_linear.smooth_flow_existence
import QSR.Release2.circle_front_linear.level_bending

/-! Magnetic-time and same-point theorems directly on the original vessel. -/
noncomputable section
namespace QSR.InteriorMagneticTime
open QSR.Target QSR.LocalJet QSR.FluxTransport Filter Set Matrix
open scoped ContDiff Topology

private theorem flows_exist : PeriodicSmoothFlowExists :=
  fun _ sy py => QSR.MagneticWiener.FlowExistence.periodic_smooth_flow sy py

/-- A genuine solution need only exist near the time in question. -/
theorem interior_magnetic_time {Ω : Set V} {B : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (flux : Flux Ω B p ψ)
    {γ : ℝ → V} {t₀ : ℝ} (inside : γ t₀ ∈ closure Ω)
    (nonwall : ∀ x∈frontier Ω, ψ x≠ψ (γ t₀))
    (ode : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (B (γ t)) t) : AnalyticAt ℝ γ t₀ :=
  interior_orbit_of_flow_existence flows_exist dom equ flux inside nonwall ode

/-- On a complete confined orbit with variable strength, neither periodicity nor a prescribed bending point is needed. -/
theorem confined_magnetic_bend_and_change {Ω : Set V} {B : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (flux : Flux Ω B p ψ)
    {γ : ℝ → V} {c : ℝ} (inside : ∀ t, γ t ∈ closure Ω) (level : ∀ t, ψ (γ t)=c)
    (nonwall : ∀ x∈frontier Ω, ψ x≠c) (ode : ∀ t, HasDerivAt γ (B (γ t)) t)
    (variableSpeed : ∃ s t, strength B (γ s)≠strength B (γ t)) :
    ∃ q, deriv γ q ×₃ deriv (deriv γ) q≠0 ∧ alongB B (γ q)≠0 :=
  confined_orbit_of_flow_existence flows_exist dom equ flux inside level nonwall ode variableSpeed

/-- A nonconstant regular flux surface contains an actual point of nonzero curvature and magnetic strength derivative. -/
theorem regular_level_bend_and_change {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    (variableStrength : ∃ y∈closure Ω, ψ y=ψ z ∧ strength B y≠strength B z) :
    ∃ y∈Ω, ψ y=ψ z ∧ B y ×₃ (fderiv ℝ B y (B y))≠0 ∧ alongB B y≠0 :=
  regular_level_of_flow_existence flows_exist dom equ qs inside regular variableStrength

#print axioms interior_magnetic_time
#print axioms confined_magnetic_bend_and_change
#print axioms regular_level_bend_and_change
end QSR.InteriorMagneticTime
