import QSR.Release2.circle_front_linear.physical_localization
import QSR.Release2.circle_front_linear.periodize
import QSR.Release2.a2.consumer

/-! Transfer magnetic-time analyticity back to the original equilibrium. -/
noncomputable section
namespace QSR.InteriorMagneticTime
open QSR.Target QSR.LocalJet QSR.Current QSR.MagneticWiener QSR.FluxTransport
open Filter Set Matrix
open scoped ContDiff Topology

/-- This universal flow construction is independent of the equilibrium and its domain. -/
def PeriodicSmoothFlowExists : Prop :=
  ∀ Y : V → V, ContDiff ℝ ∞ Y → CoverPeriodic Y → ∃ η, QSR.MagneticFlow.SmoothFlow Y η

private theorem div_trace (B : Field) (x : V) : physicalDivergence B x=(fieldJet B x).trace := by
  simp only [physicalDivergence, Matrix.trace, Matrix.diag, Fin.sum_univ_three, fieldJet, basisDirection, basisVec]

/-- Magnetic time at an individual physical point. No orbit periodicity or spatial analyticity is assumed. -/
theorem interior_orbit_of_flow_existence (flows : PeriodicSmoothFlowExists)
    {Ω : Set V} {B : Field} {p ψ : Scalar} (dom : Domain Ω) (equ : Equilibrium Ω B p)
    (flux : Flux Ω B p ψ) {γ : ℝ → V} {t₀ : ℝ} (inside : γ t₀ ∈ closure Ω)
    (nonwall : ∀ x∈frontier Ω, ψ x≠ψ (γ t₀))
    (ode : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (B (γ t)) t) : AnalyticAt ℝ γ t₀ := by
  obtain ⟨l⟩ := QSR.PhysicalLocalization.localize_nonwall_level dom equ flux _ nonwall
  have gen : l.Y=(fun y => l.cutoff y • l.B₀ y) := funext l.generator_eq
  have laws : MagneticFieldLaws l.B₀ l.J₀ l.cutoff := by
    refine ⟨l.fieldSmooth,l.currentSmooth,l.cutoffSmooth,fun x => (div_trace _ _).trans (l.field_div x),?_,?_,?_,?_⟩
    · intro x; rw [←gen,div_trace]; exact l.generator_div x
    · intro x; rw [l.current_eq]; rfl
    · intro x; rw [←l.generator_eq,←gen]; exact (l.commute x).symm
    · intro x; rw [←l.generator_eq]; exact l.first_integral x
  obtain ⟨c⟩ := compact_fields_have_periodic_copy laws l.compactField l.compactCurrent l.compactCutoff (γ t₀)
  obtain ⟨η,hη⟩ := flows (fun x => c.scalar x • c.field x) (c.laws.sf.smul c.laws.sB)
    (fun x y h => congrArg₂ HSMul.hSMul (c.scalarPeriodic x y h) (c.fieldPeriodic x y h))
  obtain ⟨U,op,inU,_,_,fc,bc,_,_⟩ := l.core
  have atU : γ t₀ ∈ U := inU ⟨inside,rfl⟩
  apply c.analytic_original_orbit hη rfl
  · simpa only [fc atU,Pi.one_apply] using one_ne_zero
  · filter_upwards [ode,ode.self_of_nhds.continuousAt (op.mem_nhds atU)] with t dt ht
    simpa only [bc ht] using dt

/-- Along a returning orbit of variable strength, both physical derivatives are nonzero at one point. -/
theorem returning_orbit_of_flow_existence (flows : PeriodicSmoothFlowExists)
    {Ω : Set V} {B : Field} {p ψ : Scalar} (dom : Domain Ω) (equ : Equilibrium Ω B p)
    (flux : Flux Ω B p ψ) {γ : ℝ → V} {c : ℝ} (inside : ∀ t, γ t ∈ closure Ω)
    (level : ∀ t, ψ (γ t)=c) (nonwall : ∀ x∈frontier Ω, ψ x≠c)
    (ode : ∀ t, HasDerivAt γ (B (γ t)) t) (variableSpeed : ∃ s t, strength B (γ s)≠strength B (γ t))
    {s t : ℝ} (st : s<t) (returns : γ s=γ t) :
    ∃ q, deriv γ q ×₃ deriv (deriv γ) q≠0 ∧ alongB B (γ q)≠0 := by
  apply QSR.MagneticTime.returning_orbit_bend_and_change equ inside _ ode variableSpeed st returns
  intro q _
  exact interior_orbit_of_flow_existence flows dom equ flux (inside q) (level q ▸ nonwall) (Eventually.of_forall ode)

#print axioms interior_orbit_of_flow_existence
#print axioms returning_orbit_of_flow_existence
end QSR.InteriorMagneticTime
