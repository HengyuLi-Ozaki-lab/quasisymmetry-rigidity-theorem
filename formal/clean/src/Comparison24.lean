import MeanMass24
import PairBounds24
import Integral24

/-! Control of the flux defect without loss of derivatives when B·u
vanishes at the front. The multiplier is the actual total-pressure offset. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.FrontCarleman QSR.RotationVariation QSR.Collar
open QSR.TransverseFlux QSR.GradedFront QSR.Rotation QSR.Source QSR.Weighted
open Set Filter MeasureTheory
open scoped Topology ContDiff
open private act_smooth from QSR.Release2.a3_turn.turn_intrinsic
set_option maxHeartbeats 1800000

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {a o w : V}
    {α β s R r l ε H : ℝ} {q χ : Smooth} {F : ℝ → V → V} {f : ℝ → ℝ}

theorem zero_comparison (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (fb : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ) (hR : r < R)
    (nz : pairing B u w = 0)
    (flow : BandFlow (band Ω ψ w r) B F) (hp : 0 < H)
    (sf : ∀ x ∈ band Ω ψ w r, ContDiffAt ℝ ∞ f (ψ x))
    (hit : ∀ x ∈ band Ω ψ w r, ∃ s ∈ Icc (-H) H, offset B p ψ f (F s x) = 0) :
    ∃ C : ℝ, ∀ t : ℝ,
      cost (band Ω ψ w r) q χ (baseline l r) t (δ ψ a o) ≤
      C * cost (band Ω ψ w r) q χ (baseline l r) t (amp B p a o) := by
  obtain ⟨d,M,σ,hd,_,hs,pair⟩ := pair_bounds ho he hq fb prep hR nz
  obtain ⟨c,_,point⟩ := force_bounds he hq fb prep hR
  let b := fun x => k u ψ a o x / j B p ψ x
  have upper (x : V) (hx : x ∈ band Ω ψ w r) :
      (δ ψ a o x + b x * g B p x)^2 ≤ c * ‖corrected (K a o) B p x‖^2 := by
    have eq : b x * g B p x = n B u p ψ a o x := by unfold b n D; ring
    rw [eq,delta_n ho he hq (prep.within hx) (prep.regular x hx) (fb.j_ne hR hx) a o]
    exact (point x hx).1
  have ce : ContinuousOn (act B (δ ψ a o)) (band Ω ψ w r) := fun x hx =>
    (act_smooth (smoothAt_of_near he.smoothB hx.1)
      (δ_smooth hq (prep.within hx) a o)).continuousAt.continuousWithinAt
  refine ⟨factorZ d (4*H^2) c M,fun t => ?_⟩
  obtain ⟨vel,ibp⟩ := offset_estimates he hq prep flow hp sf hit t
  exact comparison_integral (b:=b) (X:=amp B p a o) (e:=act B (δ ψ a o))
    (G:=g B p) (z:=δ ψ a o) (v:=offset B p ψ f) prep.compact
    (fun x _ => mass_pos q χ (baseline l r) t x) (mass_cont _ _ _ _).continuousOn
    (fun _ hx => (g_smooth he (prep.within hx)).continuousAt.continuousWithinAt)
    (fun x hx => (offset_smooth he hq.flux (prep.within hx) (sf x hx)).continuousAt.continuousWithinAt)
    (fun _ hx => (δ_smooth hq (prep.within hx) a o).continuousAt.continuousWithinAt)
    ce (fun x hx => (prep.cut.smooth x hx).continuousAt.norm.continuousWithinAt)
    hd (show 0<4*H^2 by positivity) hs pair upper vel ibp

theorem zero_window_of_band (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (side : LowerSide Ω B ψ a o α w)
    (fb : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ) (hR : r < R)
    (nz : pairing B u w = 0)
    (flow : BandFlow (band Ω ψ w r) B F) (hp : 0 < H)
    (sf : ∀ x ∈ band Ω ψ w r, ContDiffAt ℝ ∞ f (ψ x))
    (hit : ∀ x ∈ band Ω ψ w r, ∃ s ∈ Icc (-H) H, offset B p ψ f (F s x) = 0)
    {A T : ℝ} (ha : 0 < A) (bound : FieldBound q (band Ω ψ w r) A T) :
    Window W B p ψ a o w := by
  obtain ⟨C,hC,est⟩ := prep.cut.coupled prep.compact ha bound
  obtain ⟨c,cmp⟩ := zero_comparison ho he hq fb prep hR nz flow hp sf hit
  refine ⟨_,_,tag q (baseline l r),χ.value,_,max C c,prep.first,prep.compact.measurableSet,
    prep.opened,prep.covers ⟨subset_closure side.inside,rfl⟩,prep.included,prep.positive,
    hC.trans (le_max_left ..),prep.gap,?_⟩
  filter_upwards [eventually_ge_atTop (max T 1)] with t ht
  obtain ⟨is,ix,id⟩ := integral_ready prep.compact prep.within he hq.flux a o χ q (baseline l r) t
  obtain ⟨cx,_⟩ := est t ht is ix
  exact ⟨is,ix,id,cx.trans (mul_le_mul_of_nonneg_right (le_max_left ..)
    (add_nonneg (energy_nonneg t) zero_le_one)),.inl ((cmp t).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (cost_nonneg ..)))⟩

end QSR.DC.Rate
