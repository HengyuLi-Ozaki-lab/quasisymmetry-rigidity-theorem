import QSR.Release2.a3_outer.pairing_power
import QSR.Release2.a3_turn.remaining_boundary

/-! Same-point nondegeneracy arbitrarily near each point, strictly outside
the stopped level. Does not impose nondegeneracy on every outer level. -/
noncomputable section
namespace QSR.OuterPairing
open QSR.LocalJet QSR.Target QSR.FrontCramer QSR.FluxTransport QSR.TransverseFlux QSR.GradedFront
open Set Filter
open scoped Topology ContDiff

def outerMarks (Ω : Set V) (B u : Field) (ψ : Scalar) (α : ℝ) (w : V) : Set V :=
  {z | z∈Ω ∧ |ψ w-α| < |ψ z-α| ∧ grad ψ z≠0 ∧ pairing B u z≠0 ∧ alongB B z≠0}

theorem finite_outer_active_iff_closure_marks {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {w : V} (iw : w∈Ω) (reg : grad ψ w≠0) (finite : finiteC Ω B u ψ w) (α : ℝ) :
    outerActive Ω B ψ α w ↔ level Ω ψ w⊆closure (outerMarks Ω B u ψ α w) := by
  obtain ⟨n,F,δ,_,dp,F0,_,_,_,est⟩ := finite_pairing_power_band dom eq qs iw reg finite
  constructor
  · intro active x hx
    apply mem_closure_iff_frequently.mpr
    have sp := (smoothAt_of_near qs.flux.smoothFlux hx.1).continuousAt
    have near : ∀ᶠ z in 𝓝 x, |ψ z-ψ w| < δ :=
      ((sp.sub continuousAt_const).abs).eventually_lt continuousAt_const (by simpa [hx.2] using dp)
    apply (active x hx).mp
    filter_upwards [near] with z dz h
    obtain ⟨iz,out,nonzero⟩ := h
    obtain ⟨_,rz,_,low,_⟩ := est z (subset_closure iz) dz
    have off : ψ z-ψ w≠0 := fun h => (lt_irrefl _) (by simpa only [sub_eq_zero.mp h] using out)
    have pos : 0 < |F 0|/2*|ψ z-ψ w|^n := mul_pos (half_pos (abs_pos.mpr F0)) (pow_pos (abs_pos.mpr off) n)
    exact ⟨iz,out,rz,abs_pos.mp (pos.trans_le low),nonzero⟩
  · intro marked x hx
    exact (mem_closure_iff_frequently.mp (marked hx)).mono fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.2.2⟩

theorem failure_forces_closure_marks {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {α : ℝ} {a o w : V} (az : a≠0) (side : LowerSide Ω B ψ a o α w)
    (finite : finiteC Ω B u ψ w) (flat : flatH Ω B ψ w)
    (failure : ∃ z∈level Ω ψ w,symmetrySet B ψ a o∉𝓝 z) :
    level Ω ψ w⊆closure (outerMarks Ω B u ψ α w) :=
  (finite_outer_active_iff_closure_marks dom eq qs side.inside side.regular finite α).mp
    (Turn.finite_pairing_failure_requires_outer_variation dom eq qs az side finite (flat 0) (flat 1) failure)

theorem finite_type_iff_marked_closure {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ax : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V,(y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (finite : FiniteType Ω B u ψ) :
    ClosedRotationOutput Ω B p ψ a o ↔ ∀ α w, LowerSide Ω B ψ a o α w →
      finiteC Ω B u ψ w → flatH Ω B ψ w → level Ω ψ w⊆closure (outerMarks Ω B u ψ α w) →
      symmetrySet B ψ a o∈𝓝 w := by
  rw [finite_type_iff_outer_active_flat dom eq qs ax rp circle finite]
  constructor
  · intro h α w s f flat m
    exact h α w s f flat ((finite_outer_active_iff_closure_marks dom eq qs s.inside s.regular f α).mpr m)
  · intro h α w s f flat act
    exact h α w s f flat ((finite_outer_active_iff_closure_marks dom eq qs s.inside s.regular f α).mp act)

#print axioms finite_outer_active_iff_closure_marks
#print axioms failure_forces_closure_marks
#print axioms finite_type_iff_marked_closure
end QSR.OuterPairing
