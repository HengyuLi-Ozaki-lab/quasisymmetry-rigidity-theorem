import QSR.Release2.front_residuals.constant_front

noncomputable section
namespace QSR.FrontResidual
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.GradedFront
open QSR.TransverseFlux Set Filter Matrix
open scoped Topology

/-- The original graded predicates, with both variable-strength pure-pairing
alternatives supplied by the whole physical surface theorem. -/
theorem pairing_orders_cross {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {a o : V} (ax : a≠0) :
    Crosses Ω B ψ a o (fun w => (finiteC Ω B u ψ w ∨ flatC Ω B u ψ w) ∧ ¬constant Ω ψ (strength B) w) := by
  intro α w side h
  classical
  obtain ⟨order,vary⟩ := h
  have zero : vanishes Ω ψ (pairing B u) w := by
    rcases order with ⟨k,hk,before,_⟩|all
    · exact before 0 hk
    · exact all 0
  have var : ∃ y∈closure Ω,ψ y=ψ w ∧ strength B y≠strength B w := by
    by_contra! no
    exact vary (fun y hy => no y hy.1 hy.2)
  have cov x (ix : x∈Ω) (lo : |ψ x-α| < |ψ w-α|) : x∈symmetrySet B ψ a o := mem_of_mem_nhds (side.lower x (subset_closure ix) lo)
  exact pure_varying_strength_crossing dom eq qs ax side.axisValue side.inside side.away cov var
    (fun y hy l => zero y ⟨hy,l⟩) w (subset_closure side.inside) rfl

/-- Finite type still allows a flat strength profile if the pairing first varies
at a finite positive transverse order. Both obligations are kept explicitly. -/
theorem finite_type_constant_obligations {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ax : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V,(y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (ft : FiniteType Ω B u ψ) :
    ClosedRotationOutput Ω B p ψ a o ↔
      Crosses Ω B ψ a o (finiteH Ω B ψ) ∧
      Crosses Ω B ψ a o (fun w => finiteC Ω B u ψ w ∧ flatH Ω B ψ w) := by
  rw [finite_type_output_iff dom eq qs ax rp circle ft]
  exact ⟨fun h => ⟨h.finiteH_anyC,h.finiteC_flatH⟩,
    fun h => ⟨fun α w s p => pairing_orders_cross dom eq qs ax α w s ⟨Or.inl p.1,p.2⟩,h.1,h.2⟩⟩

#print axioms pairing_orders_cross
#print axioms finite_type_constant_obligations
end QSR.FrontResidual
