import Weighted
import QSR.Release2.a3_shape.profile_boundary
import QSR.Release2.a3_divergence.rotation_recovery

/-! Bridge from two local integral estimates on the actual fields to the
published circular criterion, including the converse for the fixed rotation. -/
noncomputable section
namespace QSR.Collar
open QSR.LocalJet QSR.Target QSR.Rotation QSR.GradedFront QSR.RotationVariation
open QSR.FluxTransport QSR.OuterPairing QSR.FrontCramer QSR.Weighted
open MeasureTheory Set Filter Matrix
open scoped ContDiff Topology
open private zero_pressure from QSR.Release2.a3_divergence.rotation_recovery

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {a o w : V}

def amp (B : Target.Field) (p : Scalar) (a o : V) : Scalar :=
  fun y => ‖corrected (K a o) B p y‖

def Estimate (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (a o w : V) : Prop :=
  ∃ (L W : Set V) (φ χ : Scalar) (η c : ℝ),
    L ⊆ Ω ∧ IsOpen W ∧ w ∈ W ∧ W ⊆ L ∧ 0 < η ∧ 1 ≤ c ∧
    (∀ y ∈ W, χ y = 1 ∧ η ≤ φ y) ∧
    ∀ᶠ t in atTop, IntegrableOn (density φ χ (amp B p a o) t) L volume ∧
      IntegrableOn (density φ χ (act (K a o) ψ) t) L volume ∧
      Bounds c t (energy volume L φ χ (amp B p a o) t)
        (energy volume L φ χ (act (K a o) ψ) t)

theorem continuous_amp (he : Equilibrium Ω B p) (a o : V) : ContinuousOn (amp B p a o) Ω := by
  intro y hy
  have sk : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have hb := smoothAt_of_near he.smoothB (subset_closure hy)
  have hp := smoothAt_of_near he.smoothP (subset_closure hy)
  have vc : ContinuousAt (variation (K a o) B) y :=
    (((hb.fderiv_right (m:=∞) (by simp)).clm_apply sk.contDiffAt).sub
     ((sk.contDiffAt.fderiv_right (m:=∞) (by simp)).clm_apply hb)).continuousAt
  have pc : ContinuousAt (act (K a o) p) y :=
    ((hp.fderiv_right (m:=∞) (by simp)).clm_apply sk.contDiffAt).continuousAt
  have hc : ContinuousAt (strength B) y :=
    ((dotCLM.contDiff.contDiffAt.comp y hb).clm_apply hb).continuousAt
  have hn : strength B y ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero _ (subset_closure hy))
  exact (vc.add ((pc.div hc hn).smul hb.continuousAt)).norm.continuousWithinAt

theorem estimate_germ (ho : Domain Ω) (he : Equilibrium Ω B p) (f : Flux Ω B p ψ)
    (hw : w ∈ Ω) (reg : grad ψ w ≠ 0) (e : Estimate Ω B p ψ a o w) :
    symmetrySet B ψ a o ∈ 𝓝 w := by
  obtain ⟨L,W,φ,χ,η,c,ls,wo,hw',sub,ep,hc,gap,b⟩ := e
  have sk : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have ws := sub.trans ls
  have gc : ContinuousOn (act (K a o) ψ) W := fun y hy =>
    (((smoothAt_of_near f.smoothFlux (subset_closure (ws hy))).fderiv_right (m:=∞) (by simp)).clm_apply
      sk.contDiffAt).continuousAt.continuousWithinAt
  have z := both_zero hc wo sub ep gap ((continuous_amp he a o).mono ws) gc b
  filter_upwards [wo.mem_nhds hw',zero_pressure ho he f hw reg (K a o)] with y hy pres
  have v := (z y hy).2
  have h : corrected (K a o) B p y = 0 := norm_eq_zero.mp (z y hy).1
  exact ⟨by simpa only [corrected,pres v,zero_div,zero_smul,add_zero] using h,v⟩

private theorem null_energy {L : Set V} (hl : IsOpen L) {f : Scalar} (h : ∀ y ∈ L, f y = 0)
    (φ χ : Scalar) (t : ℝ) :
    IntegrableOn (density φ χ f t) L volume ∧ energy volume L φ χ f t = 0 := by
  have ez : density φ χ f t =ᵐ[volume.restrict L] fun _ => (0:ℝ) := by
    filter_upwards [ae_restrict_mem hl.measurableSet] with y hy
    simp [density,h y hy]
  exact ⟨(integrable_congr ez).mpr (integrable_zero _ _ _), (integral_congr_ae ez).trans (integral_zero _ _)⟩

theorem germ_estimate (ho : Domain Ω) (he : Equilibrium Ω B p) (f : Flux Ω B p ψ)
    (hw : w ∈ Ω) (reg : grad ψ w ≠ 0) (g : symmetrySet B ψ a o ∈ 𝓝 w) :
    Estimate Ω B p ψ a o w := by
  have both : ∀ᶠ y in 𝓝 w, y ∈ Ω ∧ amp B p a o y = 0 ∧ act (K a o) ψ y = 0 := by
    filter_upwards [g,ho.isOpen.mem_nhds hw,forward_rotation ho he f hw reg a o] with y hy hi pr
    exact ⟨hi,norm_eq_zero.mpr (pr hy.1 hy.2),hy.2⟩
  obtain ⟨L,hL,lo,hl⟩ := mem_nhds_iff.mp both
  refine ⟨L,L,fun _ => 1,fun _ => 1,1,1,fun _ hy => (hL hy).1,lo,hl,Subset.rfl,zero_lt_one,
    le_rfl,fun _ _ => ⟨rfl,le_rfl⟩, Eventually.of_forall fun t => ?_⟩
  have fz := null_energy lo (f:=amp B p a o) (fun _ hy => (hL hy).2.1) (fun _ => 1) (fun _ => 1) t
  have gz := null_energy lo (f:=act (K a o) ψ) (fun _ hy => (hL hy).2.2) (fun _ => 1) (fun _ => 1) t
  refine ⟨fz.1,gz.1,?_⟩
  rw [fz.2,gz.2]
  simp [Bounds]

def FrontEstimates (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (a o : V) : Prop :=
  ∀ α w, LowerSide Ω B ψ a o α w →
    flatH Ω B ψ w → activeAtEveryPoint Ω B ψ w → ¬HasAngularProfile Ω B p ψ w →
    Estimate Ω B p ψ a o w

theorem closed_iff_estimates (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u)
    {r : ℝ} (ha : a ≠ 0) (hr : 0 < r)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = r) :
    ClosedRotationOutput Ω B p ψ a o ↔ FrontEstimates Ω B p ψ a o := by
  rw [circular_iff_no_angular_profile ho he q ha hr circle]
  constructor
  · intro cross α y side hf ac np
    exact germ_estimate ho he q.flux side.inside side.regular (cross α y side ⟨hf,ac,np⟩)
  · intro est α y side h
    exact estimate_germ ho he q.flux side.inside side.regular (est α y side h.1 h.2.1 h.2.2)

end QSR.Collar
