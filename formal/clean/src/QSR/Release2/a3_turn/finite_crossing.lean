import QSR.Release2.a3_turn.normal_division
import QSR.Release2.a3_turn.turn_mark
import QSR.Release2.a3_turn.turn_surface_crossing
import QSR.Release2.front_residuals.finite_remaining

/-! The entire finite transverse strength branch on the original physical
stopping level. No chart, Taylor quotient, prescribed multiplier or orbit
hypothesis is supplied by the user. -/
noncomputable section
namespace QSR.FrontCramer
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.GradedFront
open QSR.FrontResidual QSR.FrontCoordinates.ActualChart Set Filter Matrix
open scoped Topology ContDiff
open private all_or_first from QSR.Release2.a3.graded_front

theorem lower_orientation {Ω : Set V} {B : Field} {p ψ : Scalar} {a o : V} {α : ℝ} {w : V}
    (dom : Domain Ω) (flux : Flux Ω B p ψ) (side : LowerSide Ω B ψ a o α w) :
    ∃ σ : ℝ,(σ=1 ∨ σ= -1) ∧ ∀ x∈level Ω ψ w,∀ᶠ z in 𝓝 x,σ*(ψ z-ψ w)<0 →
      variation (K a o) B z=0 ∧ act (K a o) ψ z=0 := by
  obtain ⟨sg,sign,_,orient⟩ := oriented_levels side.away
  obtain ⟨_,ins,_⟩ := tokamak_regular_level_geometry dom flux side.inside side.regular
  refine ⟨sg,sign,?_⟩
  intro x hx
  have near : ∀ᶠ z in 𝓝 x, |ψ z-ψ w| < |ψ w-α| := by
    apply (((smoothAt_of_near flux.smoothFlux hx.1).continuousAt.sub continuousAt_const).abs).eventually_lt continuousAt_const
    simpa [hx.2] using side.away
  filter_upwards [near,dom.isOpen.mem_nhds (ins hx)] with z n iz
  intro neg
  have d := orient (ψ z-ψ w) n
  rw [show ψ w+(ψ z-ψ w)=ψ z by ring] at d
  have low : |ψ z-α| < |ψ w-α| := by linarith
  have mem : z∈symmetrySet B ψ a o := mem_of_mem_nhds (side.lower z (subset_closure iz) low)
  exact mem

theorem finite_strength_crosses_level {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {a o : V} {α : ℝ} {w : V}
    (side : LowerSide Ω B ψ a o α w) (finite : finiteH Ω B ψ w) :
    ∀ x∈closure Ω,ψ x=ψ w → symmetrySet B ψ a o∈𝓝 x := by
  obtain ⟨σ,sg,low⟩ := lower_orientation dom qs.flux side
  obtain ⟨n,H,f,hs,data,nonconst⟩ := NormalDivision.finiteH_representation dom eq qs side.inside side.regular finite
  have dh (x : V) (hx : x∈level Ω ψ w) : ∀ᶠ v in 𝓝 x,DifferentiableAt ℝ H (Turn.offset ψ (ψ w) v) := by
    have ct : ContinuousAt (Turn.offset ψ (ψ w)) x := (smoothAt_of_near qs.flux.smoothFlux hx.1).continuousAt.sub continuousAt_const
    have zero : Turn.offset ψ (ψ w) x=0 := sub_eq_zero.mpr hx.2
    have tend := ct.tendsto
    rw [zero] at tend
    exact (tend.eventually hs).mono fun _ h => h.differentiableAt (by simp)
  have marks := Turn.marks_of_division dom eq qs side.inside side.regular n H (fun x hx => (data x hx).1)
    dh (fun x hx => (data x hx).2) nonconst
  exact whole_level_from_small_coefficients dom eq qs side.inside side.regular a o sg marks low

theorem finite_strength_crosses {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) (a o : V) :
    Crosses Ω B ψ a o (finiteH Ω B ψ) := fun _ _ side fin =>
  finite_strength_crosses_level dom eq qs side fin _ (subset_closure side.inside) rfl

theorem circular_iff_flat_strength {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ax : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V,(y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂) :
    ClosedRotationOutput Ω B p ψ a o ↔ Crosses Ω B ψ a o (flatH Ω B ψ) := by
  rw [output_iff_constant_fronts dom eq qs ax rp circle]
  constructor
  · intro cross α w side h
    exact cross α w side (h 0)
  · intro flat α w side con
    rcases all_or_first (P:=fun j => constant Ω ψ (normalJet ψ (strength B) j) w) con with all|first
    · exact flat α w side all
    · exact finite_strength_crosses dom eq qs a o α w side first

theorem finite_type_iff_flat_pairing_leaf {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ax : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V,(y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (ft : FiniteType Ω B u ψ) :
    ClosedRotationOutput Ω B p ψ a o ↔ Crosses Ω B ψ a o (fun w => finiteC Ω B u ψ w ∧ flatH Ω B ψ w) := by
  rw [finite_type_constant_obligations dom eq qs ax rp circle ft]
  exact and_iff_right (finite_strength_crosses dom eq qs a o)

theorem circular_output_of_finite_strength_levels {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ax : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V,(y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (levels : ∀ w∈Ω,grad ψ w≠0 → ∃ j : ℕ,¬constant Ω ψ (normalJet ψ (strength B) j) w) :
    ClosedRotationOutput Ω B p ψ a o := by
  apply (circular_iff_flat_strength dom eq qs ax rp circle).mpr
  intro α w side all
  obtain ⟨j,d⟩ := levels w side.inside side.regular
  exact (d (all j)).elim

#print axioms finite_strength_crosses_level
#print axioms circular_iff_flat_strength
#print axioms finite_type_iff_flat_pairing_leaf
#print axioms circular_output_of_finite_strength_levels
end QSR.FrontCramer
