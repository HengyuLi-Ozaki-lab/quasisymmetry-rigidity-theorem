import Ordinary14

/-! The constant normal first jet on the actual stopping surface.
Only the first two strength traces enter. The coefficient is relative to
the original flux, before choosing the outward orientation. -/
noncomputable section
namespace QSR.DC
open QSR.LocalJet QSR.Target QSR.GradedFront QSR.RotationVariation QSR.FluxTransport
open QSR.TokamakMeridionalObstruction QSR.FrontCramer QSR.FrontCramer.Turn Set Filter
open scoped Topology ContDiff
open private total_smooth from QSR.Release2.a3_divergence.physical_cramer
open private norm_total from QSR.Release2.a3_turn.turn_isodynamic

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {a o w x : V} {α : ℝ}

theorem normal_front_two (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (iw : w ∈ Ω) (reg : grad ψ w ≠ 0)
    (h0 : constant Ω ψ (strength B) w)
    (h1 : constant Ω ψ (normalJet ψ (strength B) 1) w) :
    ∃ μ : ℝ, μ ≠ 0 ∧ ∀ x ∈ level Ω ψ w, grad (totalPressure p B) x = μ • grad ψ x := by
  obtain ⟨P,pr⟩ := hq.flux.pressureProfile
  obtain ⟨_,inside,rs⟩ := tokamak_regular_level_geometry ho hq.flux iw reg
  let μ := act (fluxNormal ψ) (totalPressure p B) w
  refine ⟨μ,normal_total_nonzero ho he hq iw reg h0 h1 w ⟨subset_closure iw,rfl⟩,?_⟩
  intro x hx
  have n : act (fluxNormal ψ) (totalPressure p B) x = μ := by
    dsimp only [μ]
    rw [norm_total ho he hq (inside hx) (rs x hx) pr,norm_total ho he hq iw reg pr,hx.2]
    exact congrArg (_ + ·) (h1 x hx)
  have face : ∀ᶠ y in 𝓝 x, ψ y = ψ x → totalPressure p B y = 2 * P (ψ w) + strength B w := by
    filter_upwards [ho.isOpen.mem_nhds (inside hx)] with y hy e
    have eq := e.trans hx.2
    rw [totalPressure,pr y (subset_closure hy),eq,h0 y ⟨subset_closure hy,eq⟩]
  exact regular_face_first_jet (smoothAt_of_near hq.flux.smoothFlux hx.1) (rs x hx)
    ((total_smooth he (inside hx)).differentiableAt (by simp)) face n

theorem normal_front (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (side : LowerSide Ω B ψ a o α w) (fl : flatH Ω B ψ w) :
    ∃ μ : ℝ, μ ≠ 0 ∧ ∀ x ∈ level Ω ψ w, grad (totalPressure p B) x = μ • grad ψ x :=
  normal_front_two ho he hq side.inside side.regular (fl 0) (fl 1)

end QSR.DC
