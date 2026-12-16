import ShapeW4c
import PolyW4c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 74000

namespace Transport4c

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r E u x y s : K}

variable {σ : ℕ → K}

/-- The transport test applies to every pair of polynomials in the actual
  small parameter, the moving residue coordinate and the shear. -/
noncomputable def Mixed (O : ValuationSubring K) (M : IntermediateField ℂ K)
    (r E A d w : K) : Prop :=
  ∀ x ∈ coefficients A d w, ∀ z ∈ coefficients A d w,
    ∀ y ∈ M, y ∈ O → Reduces O (r*δ y) 0 →
      Tiny134 O (E^2) (A*(x+E*z)-E^2*y) → Reduces O y 0

theorem slow (c : Base139 O σ) (eq : Rates σ r) : ModeW4b O r 0 (σ 9) := by
  refine ⟨?_,c.ng⟩
  have q := (scale_base c).2.mul
    (Reduces.self (⟨_,(low_coeff c).1⟩ : O))
  rw [zero_mul] at q
  rw [eq.a,Int.cast_zero]
  convert q.neg using 1
  · change _ = -(base σ*calm σ)
    field_simp [c.ng]
    ring
  · rw [neg_zero]

theorem mixed (b : Clock O M r) (c : Base139 O σ)
    (law : ∀ i : ℕ, i < 16 → r*δ (σ i) = (drive131 i).eval σ)
    (mi : ∀ j, σ j ∈ M)
    (i₀ : Band O M r (base σ) (σ 0)) (a₀ : Band O M r (base σ) (σ 2))
    (b₀ : Band O M r (base σ) (σ 3)) (graph : GraphW4a O σ) :
    Mixed O M r (base σ) (σ 9) (σ 10) (σ 11) := by
  have eq := rates law
  obtain ⟨_,_,_,_,_,_,cases⟩ := graph
  have f : ∃ u, Frame O M r (base σ) u := by
    rcases cases with ⟨_,g⟩|⟨_,g⟩
    · exact ⟨_,shape0 b c eq mi g⟩
    · exact ⟨_,shape1 b c eq mi (low_coeff c).1 g⟩
  obtain ⟨u,f⟩ := f
  obtain ⟨a,d,w⟩ := slow_rates f c eq mi i₀ a₀ b₀
  intro x px z pz y my oy dy e
  exact f.split (slow c eq) (mi 9) c.sa (strong_adjoin f a d w px)
    (strong_adjoin f a d w pz).band my oy dy e

theorem clock {Ω : Set V} {B v : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    {h : Ready v m} {η : K} {d : ResidueField O}
    (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/r) d) (mr : r ∈ intrinsic h) :
    Clock O (intrinsic h) r := by
  refine ⟨co,mr,intrinsic_stable h,?_,fun _ m _ e => e.rate tan nd scale m⟩
  intro z hz
  have t := O.mul_mem _ _ (as_member (scale.inv nd)) (tan.log z hz)
  rwa [inv_div,←mul_div_assoc,←mul_assoc,div_mul_cancel₀ _ tan.ne] at t


end Transport4c
end QSR.Integration.Ord.AxisField.Lower

