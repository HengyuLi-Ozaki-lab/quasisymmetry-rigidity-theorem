import Split22
import Gain22
import Force22

/-! Construction of the exact Source.Fronts witnesses for nonzero pairing. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.Rotation QSR.FrontCarleman QSR.RotationVariation
open QSR.TransverseFlux QSR.GradedFront QSR.Source QSR.Collar QSR.Weighted
open QSR.FrontCramer QSR.OuterPairing QSR.TokamakMeridionalObstruction Set Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1300000

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {a o w : V}
    {α β s R r l ε : ℝ} {q χ : Smooth}

def Window (W : Set V) (B : Target.Field) (p ψ : Scalar) (a o w : V) : Prop :=
    ∃ (L U : Set V) (φ χ : Scalar) (η k : ℝ),
      L ⊆ W ∧ MeasurableSet L ∧ IsOpen U ∧ w ∈ U ∧ U ⊆ L ∧ 0 < η ∧ 1 ≤ k ∧
      (∀ y ∈ U, χ y = 1 ∧ η ≤ φ y) ∧
      ∀ᶠ t in atTop, IntegrableOn (density φ χ (source a o B p) t) L volume ∧
        IntegrableOn (density φ χ (amp B p a o) t) L volume ∧
        IntegrableOn (density φ χ (act (K a o) ψ) t) L volume ∧
        SourceBounds k t (Weighted.energy volume L φ χ (amp B p a o) t)
          (Weighted.energy volume L φ χ (act (K a o) ψ) t) (Weighted.energy volume L φ χ (source a o B p) t)

theorem window_of_band (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (side : LowerSide Ω B ψ a o α w)
    (fb : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ)
    (hr : 0 < r) (hR : r < R) (small : r < |ψ w-α|) (hl : 0 < l)
    (zo : IsOpen Z)
    (phase : ∀ x ∈ Z, q x = Real.exp (-l*(orientation ψ w α*(ψ x-ψ w))))
    (nz : pairing B u w ≠ 0)
    {A T : ℝ} (ha : 0 < A) (bound : FieldBound q (band Ω ψ w r) A T) :
    Window W B p ψ a o w := by
  obtain ⟨C,hC,est⟩ := prep.cut.coupled prep.compact ha bound
  obtain ⟨c,hc,point⟩ := force_bounds he hq fb prep hR
  obtain ⟨k,hk,ev⟩ := gain_estimate ho he hq side fb prep hr hR small hl zo phase nz
  obtain ⟨d,hd,force⟩ := cost_slope prep.cut prep.compact
    (forcing_cont ho he hq fb prep hR) hc (fun x hx => (point x hx).2)
  refine ⟨_,_,tag q (baseline l r),χ.value,_,_,prep.first,prep.compact.measurableSet,prep.opened,
    prep.covers ⟨subset_closure side.inside,rfl⟩,prep.included,prep.positive,
    budget_one hC hc hk hd,prep.gap,?_⟩
  filter_upwards [ev,eventually_ge_atTop (max T 1)] with t gain ht
  have tp : 0 ≤ t := le_trans (by norm_num : (0:ℝ) ≤ 1) ((le_max_right ..).trans ht)
  obtain ⟨is,ix,id⟩ := integral_ready prep.compact prep.within he hq.flux a o χ q (baseline l r) t
  obtain ⟨cx,cg⟩ := est t ht is ix
  have ampEst := cost_amplitude prep.cut prep.compact (S_cont ho he hq fb prep hR)
    (fun x hx => (point x hx).1) t
  exact ⟨is,ix,id,source_of_gain hC hc hk hd tp (energy_nonneg t) (energy_nonneg t)
    (slope_nonneg t prep.cut) cx cg (split_input ho he hq fb prep hR t) ampEst gain (force t tp)⟩

end QSR.DC.Rate
