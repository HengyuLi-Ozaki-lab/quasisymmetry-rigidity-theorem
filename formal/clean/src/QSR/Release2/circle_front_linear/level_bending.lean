import QSR.Release2.circle_front_linear.confined_orbit
import QSR.Release2.md.obstruction_level
import QSR.Release2.mb.complete_surface

/-! One physical point on each nonisodynamic regular level carries both observations. -/
noncomputable section
namespace QSR.InteriorMagneticTime
open QSR.Target QSR.LocalJet QSR.FluxTransport QSR.CommutingFlows Filter Set Matrix
open scoped ContDiff Topology

/-- Surface nonconstancy suffices. The input does not designate a field line or a bending point. -/
theorem regular_level_of_flow_existence (flows : PeriodicSmoothFlowExists)
    {Ω : Set V} {B u : Field} {p ψ : Scalar} (dom : Domain Ω)
    (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    (variableStrength : ∃ y∈closure Ω, ψ y=ψ z ∧ strength B y≠strength B z) :
    ∃ y∈Ω, ψ y=ψ z ∧ B y ×₃ (fderiv ℝ B y (B y))≠0 ∧ alongB B y≠0 := by
  let S := {x∈closure Ω | ψ x=ψ z}
  obtain ⟨_,interiorS,_⟩ := tokamak_regular_level_geometry dom qs.flux inside regular
  obtain ⟨a,ha,ga⟩ : ∃ a∈S, alongB B a≠0 := by
    by_contra! no
    obtain ⟨y,hy,ly,neq⟩ := variableStrength
    exact neq (strongQS_field_strength_constant_on_regular_level dom equ qs inside regular
      (fun x h l => no x ⟨h,l⟩) y hy ly)
  obtain ⟨X,_,_,_,_,_,agree,flow,_,pres,_⟩ := physical_field_pair_complete dom equ qs inside regular
  let γ := fun t => flow.atTime t a
  have hs (t) : γ t∈S := pres t ha
  have ode (t) : HasDerivAt γ (B (γ t)) t := (agree _ (hs t)).1.self_of_nhds ▸ flow.velocity a t
  have start : γ 0=a := flow.zero a
  have varies : ∃ s t, strength B (γ s)≠strength B (γ t) := by
    by_contra! flat
    have fixed : strength B ∘ γ = fun _ => strength B (γ 0) := funext (fun t => flat t 0)
    have h := smoothAt_of_near equ.smoothB (hs 0).1
    have d : DifferentiableAt ℝ (strength B) (γ 0) :=
      ((dotCLM.contDiff.contDiffAt.comp _ h).clm_apply h).differentiableAt (by simp)
    have at0 := (d.hasFDerivAt.comp_hasDerivAt 0 (ode 0)).deriv
    rw [fixed,deriv_const] at at0
    exact ga (by simpa only [alongB,start] using at0.symm)
  obtain ⟨_,_,_,ends⟩ := tokamak_flux_endpoints dom qs.flux
  have nw (x) (hx : x∈frontier Ω) : ψ x≠ψ z := by
    intro eqn
    have wall := (ends x hx.1).2.1.mpr hx
    have zin := (ends z (subset_closure inside)).2.1.mp (eqn ▸ wall)
    exact zin.2 (by simpa only [dom.isOpen.interior_eq] using inside)
  obtain ⟨t,bend,change⟩ := confined_orbit_of_flow_existence flows dom equ qs.flux (fun q => (hs q).1)
    (fun q => (hs q).2) nw ode varies
  have vels : deriv γ=B ∘ γ := funext (fun q => (ode q).deriv)
  have db := (smoothAt_of_near equ.smoothB (hs t).1).differentiableAt (by simp)
  have acc := (db.hasFDerivAt.comp_hasDerivAt t (ode t)).deriv
  rw [vels,acc] at bend
  exact ⟨γ t,interiorS (hs t),(hs t).2,bend,change⟩

#print axioms regular_level_of_flow_existence
end QSR.InteriorMagneticTime
