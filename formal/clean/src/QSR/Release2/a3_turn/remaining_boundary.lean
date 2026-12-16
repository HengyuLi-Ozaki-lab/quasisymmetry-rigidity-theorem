import QSR.Release2.a3_turn.turn_isodynamic

/-! The original circular-axis output and the precise class of flat surfaces
requiring continuation. The last equivalence locates variation strictly
outside the known band, using the original flux rather than an orientation. -/
noncomputable section
namespace QSR.FrontCramer
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.GradedFront
open QSR.TokamakMeridionalObstruction Set Filter
open scoped Topology

def activeAtEveryPoint (Ω : Set V) (B : Field) (ψ : Scalar) (w : V) : Prop :=
  ∀ x∈level Ω ψ w, ∃ᶠ z in 𝓝 x, alongB B z≠0

def outerActive (Ω : Set V) (B : Field) (ψ : Scalar) (α : ℝ) (w : V) : Prop :=
  ∀ x∈level Ω ψ w, ∃ᶠ z in 𝓝 x, z∈Ω ∧ |ψ w-α| < |ψ z-α| ∧ alongB B z≠0

theorem circular_iff_active_flat {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ax : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V,(y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂) :
    ClosedRotationOutput Ω B p ψ a o ↔
      Crosses Ω B ψ a o (fun w => flatH Ω B ψ w ∧ activeAtEveryPoint Ω B ψ w) := by
  rw [circular_iff_flat_strength dom eq qs ax rp circle]
  constructor
  · exact fun cross α w side hc => cross α w side hc.1
  · intro cross α w side flat
    by_contra failed
    have fail : ∃ y∈level Ω ψ w,symmetrySet B ψ a o∉𝓝 y := ⟨w,⟨subset_closure side.inside,rfl⟩,failed⟩
    exact failed (cross α w side ⟨flat,Turn.noncrossing_requires_magnetic_variation dom eq qs side
      (flat 0) (flat 1) fail⟩)

theorem finite_type_iff_outer_active_flat {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ax : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V,(y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (ft : FiniteType Ω B u ψ) :
    ClosedRotationOutput Ω B p ψ a o ↔ ∀ α w, LowerSide Ω B ψ a o α w →
      finiteC Ω B u ψ w → flatH Ω B ψ w → outerActive Ω B ψ α w → symmetrySet B ψ a o∈𝓝 w := by
  rw [finite_type_iff_flat_pairing_leaf dom eq qs ax rp circle ft]
  constructor
  · exact fun cross α w side fin flat _ => cross α w side ⟨fin,flat⟩
  · intro cross α w side h
    by_contra failed
    have fail : ∃ y∈level Ω ψ w,symmetrySet B ψ a o∉𝓝 y := ⟨w,⟨subset_closure side.inside,rfl⟩,failed⟩
    exact failed (cross α w side h.1 h.2 (Turn.finite_pairing_failure_requires_outer_variation
      dom eq qs ax side h.1 (h.2 0) (h.2 1) fail))

theorem circular_output_of_strength_or_patch {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ax : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V,(y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (levels : ∀ w∈Ω,grad ψ w≠0 →
      (∃ j : ℕ, ¬constant Ω ψ (normalJet ψ (strength B) j) w) ∨
        ∃ x∈level Ω ψ w, ∀ᶠ z in 𝓝 x, alongB B z=0) :
    ClosedRotationOutput Ω B p ψ a o := by
  apply (circular_iff_active_flat dom eq qs ax rp circle).mpr
  intro _ w side h
  rcases levels w side.inside side.regular with ⟨j,nonconst⟩|⟨x,hx,patch⟩
  · exact (nonconst (h.1 j)).elim
  · exact ((h.2 x hx).and_eventually patch).exists.elim fun _ v => (v.1 v.2).elim

#print axioms circular_iff_active_flat
#print axioms finite_type_iff_outer_active_flat
#print axioms circular_output_of_strength_or_patch
end QSR.FrontCramer
