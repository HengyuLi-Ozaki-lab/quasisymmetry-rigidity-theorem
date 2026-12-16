import QSR.Release2.front_residuals.pure_crossing
import QSR.Release2.a3.graded_front

/-! The only remaining circular-axis stopping levels have constant magnetic strength. -/
noncomputable section
namespace QSR.FrontResidual
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.GradedFront
open Set Filter Matrix
open scoped Topology

def VaryingRegularLevels (Ω : Set V) (B : Field) (ψ : Scalar) : Prop :=
  ∀ w∈Ω,grad ψ w≠0 → ∃ y∈closure Ω,ψ y=ψ w ∧ strength B y≠strength B w

theorem output_iff_constant_fronts {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ax : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V,(y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂) :
    ClosedRotationOutput Ω B p ψ a o ↔ Crosses Ω B ψ a o (constant Ω ψ (strength B)) := by
  have full := strongQS_circular_output_iff_degenerate_front_extension dom eq qs ax rp circle
  constructor
  · intro out α w side const
    exact full.mp out α side.axisValue w side.inside side.regular side.away side.lower (Or.inr const)
  · intro rest
    apply full.mpr
    intro α axis w iw dw away lower S alt
    let side : LowerSide Ω B ψ a o α w := ⟨axis,iw,dw,away,lower⟩
    by_cases con : constant Ω ψ (strength B) w
    · exact rest α w side con
    · have var : ∃ y∈closure Ω,ψ y=ψ w ∧ strength B y≠strength B w := by
        by_contra! no
        exact con (fun y hy => no y hy.1 hy.2)
      have pure := alt.resolve_right con
      have cov x (hx : x∈Ω) (lo : |ψ x-α| < |ψ w-α|) := mem_of_mem_nhds (lower x (subset_closure hx) lo)
      exact pure_varying_strength_crossing dom eq qs ax axis iw away cov var
        (fun y hy h => pure y ⟨hy,h⟩) w (subset_closure iw) rfl

theorem circular_output_of_varying_levels {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ax : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V,(y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (varying : VaryingRegularLevels Ω B ψ) : ClosedRotationOutput Ω B p ψ a o := by
  apply (output_iff_constant_fronts dom eq qs ax rp circle).mpr
  intro α w side con
  obtain ⟨y,hy,level,ne⟩ := varying w side.inside side.regular
  exact (ne (con y ⟨hy,level⟩)).elim

#print axioms output_iff_constant_fronts
#print axioms circular_output_of_varying_levels
end QSR.FrontResidual
