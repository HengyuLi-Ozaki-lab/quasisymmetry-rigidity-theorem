import Assembly7

/-! Retain the full moving axes when calibrating the measured profiles.
All coefficients and representatives come from this one marked disk. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open Set Filter
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}

theorem moving (h : Ready u m) (ho : Domain Ω)
    (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    ∃ (r : Remaining) (l : Fin 5 → ℝ) (c q : ℝ) (P C : ℝ → ℝ) (A : ℝ → Axes) (F : Physical.Z → V),
      q^2 = m.h ∧ Profiles (m.params r) c q (Ψ m.x) P C ∧
      ∀ i, Moving.Slice m u p r l c q P C A F i := by
  obtain ⟨c,q,K,lam,e,ax⟩ := physical_axis ho he hq
  obtain ⟨T,un⟩ := Plate.exists_unphased ho he hq ax h
  obtain ⟨R,sh⟩ := Plate.realize ho he hq ax un
  obtain ⟨ix,iy⟩ := Plate.forced ho he hq ax h sh
  obtain ⟨P₀,C₀,F₀,disk⟩ := Plate.recover ho he hq ax h sh ix iy
  have flow := disk.initial ho he hq ax h
  have forms := Moving.Initial.propagate flow ho he hq ax
  obtain ⟨P,C,F,A,l,r,pm,sp,sc,slices⟩ :=
    Mark.moving_of_frame ho he hq (Mark.frame_of_forms forms)
  let i : m.interval := ⟨0,by simpa [Mark.interval] using m.arc.origin⟩
  have origin : m.path i.val = m.x := by simpa [i,Mark.path,unitCurve] using m.arc.mark
  have hit := (slices i).center.trans origin
  have cm : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] m.x] C ∘ Ψ := by
    rw [← hit]
    exact (slices i).reps.self_of_nhds.2.1
  obtain ⟨q2,pro⟩ :=
    profiles_at_mark m r ho he hq ax (slices i).atF.self_of_nhds hit pm cm sp sc
  exact ⟨measured r K c q (Ψ m.x) P C,l,c,q,P,C,A,F,q2,pro,slices⟩

end QSR.Integration.Ord.Lead.Perm.Body
