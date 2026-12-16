import QSR.Release2.front_residuals.join_rows
import QSR.Release2.front_residuals.elliptic_source
import QSR.Release2.front_residuals.transport_physical
import QSR.Release2.front_residuals.velocity_common
import QSR.Release2.front_residuals.core_neighborhood
import QSR.Release2.front_residuals.surface_transport

/-! Entire original pure regular level, with arbitrary order of vanishing of B·u. -/
noncomputable section
namespace QSR.FrontResidual
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FrontCoordinates
open QSR.FrontCoordinates.ActualChart QSR.FrontCarleman QSR.FrontCutoff QSR.FrontVelocity
open QSR.FluxTransport QSR.TokamakMeridionalObstruction QSR.FrontInvariant Set Filter Metric Matrix
open scoped Topology

theorem pure_varying_strength_crossing {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {z : V} (iz : z∈Ω) (pos : 0 < |ψ z-α|)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ z-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (nonconstant : ∃ y∈closure Ω, ψ y=ψ z ∧ strength B y≠strength B z)
    (pure : ∀ y∈closure Ω, ψ y=ψ z → B y ⬝ᵥ u y=0) :
    ∀ x∈closure Ω,ψ x=ψ z → {v | variation (K a o) B v=0 ∧ act (K a o) ψ v=0}∈𝓝 x := by
  obtain ⟨y,iy,lev,J,r,H,F,c,⟨f⟩⟩ := original_physical_family dom eq qs ax axisValue iz pos covered nonconstant pure
  have away : 0 < |ψ y-α| := by rwa [lev]
  have reg : grad ψ y≠0 := fun v => (sub_ne_zero.mp (abs_pos.mp away)) (axisValue y (subset_closure iy) v)
  obtain ⟨sign,unit,_,orient⟩ := oriented_levels away
  have normS : |sign|=1 := by rcases unit with h|h <;> simp [h]
  have nz : sign≠0 := fun v => by simp [v] at normS
  let cap := min (f.b/2) |ψ y-α|
  have cp : 0<cap := lt_min (half_pos f.bp) away
  obtain ⟨G⟩ := common_box_exists c dom eq qs (sign:=sign) (ε:=1) cp nz
  have band := G.small.trans_le (min_le_left _ _)
  have range (s : ℝ) (hs : s∈Icc (-G.b) G.b) : |ψ y+s-α|-|ψ y-α|=sign*s :=
    orient s ((abs_le.mpr hs).trans_lt (G.small.trans_le (min_le_right _ _)))
  have cov : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0 := by rwa [lev]
  obtain ⟨h,hp,sz,⟨w⟩⟩ := common_box_tests f dom eq qs G cov
  have row1 := common_elliptic_source f dom eq qs G band normS zero_lt_one cov range w
  have row2 := G.actual_second_slice f dom eq qs cov normS zero_lt_one band range (by linarith [G.pos] : 2*h≤G.b) w
  obtain ⟨b,_,lt₁,gone⟩ := common_source_crossing G w.field w.speed (fun i => ⟨w.fieldCS i,w.fieldSupp i⟩)
    w.speedCS (fun x hx => (w.speedSupp hx).2) (strict_gap G.lp zero_lt_one hp) row1 row2
  exact fun x hx hxz => whole_surface_of_core c dom eq qs iy reg
    (w.center_orbit_neighborhood G dom eq qs lt₁ gone) x hx (hxz.trans lev.symm)

#print axioms pure_varying_strength_crossing
end QSR.FrontResidual
