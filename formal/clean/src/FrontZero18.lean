import Front18

/-! Direct use of the double-zero exclusion when the original pairing
vanishes. This proof needs no transport of the rotation flux ratio. -/
noncomputable section
namespace QSR.DC
open QSR.Target QSR.LocalJet QSR.GradedFront QSR.Rotation QSR.RotationVariation
open QSR.FluxTransport QSR.TokamakMeridionalObstruction Matrix Filter Set
open scoped Topology

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {a o w : V} {α : ℝ}
  (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
  (side : LowerSide Ω B ψ a o α w)
include ho he hq side

theorem front_pairing_ne_of_zero (an : a ≠ 0)
    (h0 : constant Ω ψ (strength B) w) (h1 : constant Ω ψ (normalJet ψ (strength B) 1) w)
    (hz : B w ⬝ᵥ u w = 0) (x : V) (hx : x ∈ level Ω ψ w) :
    B x ⬝ᵥ K a o x ≠ 0 := by
  intro hit
  obtain ⟨compact,inside,regular⟩ := tokamak_regular_level_geometry ho hq.flux side.inside side.regular
  have C := strongQS_regular_level_pairing ho he hq side.inside side.regular
  have I := front_pairing ho he hq side
  have tr := front_trace ho he hq side
  exact no_double_zero_constant_strength_jets ho he hq compact ⟨x,hx⟩ inside
    (fun y hy => by
      filter_upwards [ho.isOpen.mem_nhds (inside hy)] with z hz eq
      exact ⟨subset_closure hz,eq.trans hy.2⟩)
    (fun _ hy => hy.2) regular an (fun y hy => (tr y hy).2.1) (fun y hy => (tr y hy).1)
    (fun y hy => (C y hy.1 hy.2).trans hz)
    (fun y hy => (I y hy).trans ((I x hx).symm.trans hit)) h0 h1

end QSR.DC
