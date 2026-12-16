import QSR.Release2.a3_shape.shape_crossing
import QSR.Release2.a3_outer.outer_marks
import QSR.Release2.a3_turn.strength_witness

noncomputable section
namespace QSR.FrontCramer
open QSR.LocalJet QSR.Target QSR.GradedFront QSR.RotationVariation QSR.FluxTransport QSR.OuterPairing
open Set Filter
open scoped Topology

theorem circular_iff_no_angular_profile {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ax : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V,(y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂) :
    ClosedRotationOutput Ω B p ψ a o ↔ Crosses Ω B ψ a o (fun w =>
      flatH Ω B ψ w ∧ activeAtEveryPoint Ω B ψ w ∧ ¬HasAngularProfile Ω B p ψ w) := by
  rw [circular_iff_active_flat dom eq qs ax rp circle]
  constructor
  · exact fun c α w side h => c α w side ⟨h.1,h.2.1⟩
  · intro c α w side h
    by_cases prof : HasAngularProfile Ω B p ψ w
    · exact angular_profile_crosses_level dom eq qs side (h.1 0) (h.1 1) prof w ⟨subset_closure side.inside,rfl⟩
    · exact c α w side ⟨h.1,h.2,prof⟩

theorem finite_type_iff_no_angular_profile {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ax : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V,(y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (ft : FiniteType Ω B u ψ) :
    ClosedRotationOutput Ω B p ψ a o ↔ ∀ α w, LowerSide Ω B ψ a o α w →
      finiteC Ω B u ψ w → flatH Ω B ψ w → level Ω ψ w ⊆ closure (outerMarks Ω B u ψ α w) →
      ¬HasAngularProfile Ω B p ψ w → symmetrySet B ψ a o∈𝓝 w := by
  rw [finite_type_iff_marked_closure dom eq qs ax rp circle ft]
  constructor
  · exact fun c α w side f h m _ => c α w side f h m
  · intro c α w side f h m
    by_cases prof : HasAngularProfile Ω B p ψ w
    · exact angular_profile_crosses_level dom eq qs side (h 0) (h 1) prof w ⟨subset_closure side.inside,rfl⟩
    · exact c α w side f h m prof

theorem circular_output_of_strength_patch_or_profile {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ax : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V,(y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (levels : ∀ w∈Ω,grad ψ w≠0 →
      (∃ j : ℕ, ¬constant Ω ψ (normalJet ψ (strength B) j) w) ∨
      (∃ x∈level Ω ψ w, ∀ᶠ z in 𝓝 x, alongB B z=0) ∨ HasAngularProfile Ω B p ψ w) :
    ClosedRotationOutput Ω B p ψ a o := by
  apply (circular_iff_no_angular_profile dom eq qs ax rp circle).mpr
  intro _ w side h
  rcases levels w side.inside side.regular with ⟨j,change⟩|⟨x,hx,loc⟩|shape
  · exact (change (h.1 j)).elim
  · exact ((h.2.1 x hx).and_eventually loc).exists.elim fun _ v => (v.1 v.2).elim
  · exact (h.2.2 shape).elim

end QSR.FrontCramer
namespace QSR.ControlWitness
open QSR.Target QSR.FrontCramer
theorem solovev_mixed_profile_output : ClosedRotationOutput omega B p psi axisNormal 0 := by
  apply circular_output_of_strength_patch_or_profile witness_domain equilibrium strong_qs axis_normal_nonzero
    zero_lt_one witness_circle
  intro w iw reg
  obtain ⟨y,hy,lev,d⟩ := solovev_varying_regular_levels w iw reg
  exact Or.inl ⟨0,fun c => d (c y ⟨hy,lev⟩)⟩
end QSR.ControlWitness
#print axioms QSR.FrontCramer.circular_iff_no_angular_profile
#print axioms QSR.FrontCramer.finite_type_iff_no_angular_profile
#print axioms QSR.FrontCramer.circular_output_of_strength_patch_or_profile
#print axioms QSR.ControlWitness.solovev_mixed_profile_output
